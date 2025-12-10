# -*- coding: utf-8 -*-
"""
    Brief: Main parameters classes
"""
#-- Import --#
from math import sqrt, exp, log, log2, floor, ceil, pi, e
from scipy.special import comb
from scipy.optimize import root
from sympy import isprime, prevprime, nextprime, divisors
from estimate_SIS_LWE import *
#-- End Import --#

#-- Global Parameters --#
COST_MODEL      = 'realistic_sieving'
ROUGH           = True
QUANTUM         = False # False for classical security level
LOG2_EPS        = -40
SPECTRAL_SLACK  = 6
Q_H1            = 2**64
Q_H2            = 2**64
Q_H3            = 2**64
#-- End Global Parameters --#

def c_star(dim:int, sec:float):
    """
    Find the Gaussian tailcut rate c so that the upper bound c*s*sqrt(dim) is
    verified with probability at least 1 - 2^(-sec)
    - input:
        (int)   dim     -- Dimension
        (int)   sec     -- Security parameter
    - output:
        (flt)   c_star  -- Tailcut rate
    """
    f = lambda c: sec + dim * (log2(c * sqrt(2*pi)) + (1/2 - pi*c**2)*log2(e))
    return root(f, 1)['x'][0]

class Join_Parameters:
    """
    Main class containing all the parameters for the 
    signature scheme. 
    """

    def __init__(self, target_bitsec:int, n1:int, n2:int, d:int, l:int, q_start:int):
        """
        Computing all the signature parameters
        - input:
            (int)   target_bitsec   -- Target bit security or security parameter
            (int)   n1              -- Ring degree for non-revocation
            (int)   n2              -- Ring degree for registration
            (int)   d               -- Module rank
            (int)   l               -- Number of dropped gadget entries
            (int)   q_start         -- Starting search modulus (q largest adequately splitted prime below q_start)
        """
        ### Parameters

        # Security parameter
        self.sec = target_bitsec

        # Degree of the ring R = Z[X]/<X^n2 + 1>
        self.n = n2

        # M-SIS module rank 
        self.d = d

        # Maximal number of signature queries (hardcoded)
        self.Q_join = 2 ** 32

        # Number of splitting factors for modulus (hardcoded)
        self.kappa = 2

        # Finding the largest prime modulus splitting in kappa factors below q_start
        q = prevprime(q_start + 1)
        while (q%(4*self.kappa) != 2*self.kappa + 1) or (q < (2*sqrt(self.kappa)) ** self.kappa):
            q = prevprime(q)
        self.q = q

        # Finding minimum Hamming weight for the tag space
        w = 1
        while comb(self.n, w) < self.Q_join:
            w += 1
        self.w = w

        # Gadget base for the gadget vector g = [1 b b^2 ... b^(k-1)]
        self.b = ceil(q ** (1/5))

        # Gadget dimension
        self.k = ceil(log(self.q) / log(self.b))

        # Number of dropped gadget entries 
        self.l = l

        # Signed message length (i.e., theta_{1,2}(s))
        self.m = n1 // self.n

        # Smoothing parameters
        self.smoothing_ndk = sqrt((log(2 * self.n * self.d * self.k) - LOG2_EPS * log(2)) / pi)

        # Temporary variables: 
        #   - bound on spectral norm of R
        #   - bound on euclidean norm of U*m
        norm_Ri = 3/4 * (sqrt(self.d * self.n) + sqrt((self.k - self.l) * self.d * self.n) + SPECTRAL_SLACK)
        norm_Si_m = sqrt(self.n * self.d / 2) * sqrt(self.m * self.n)

        # Computing Gaussian widths for truncated sampler
        self.s_G = self.smoothing_ndk * sqrt(self.b ** 2 + 1)
        self.s_1_no_rej = self.smoothing_ndk * (self.b + 1/self.b) * sqrt(4*self.w**2 + 3*norm_Ri**2)
        self.s_2 = self.smoothing_ndk * (self.b + 1/self.b) * 2*self.w
        self.s_3_no_rej = self.smoothing_ndk * (self.b + 1/self.b) * sqrt(3) * norm_Ri
        self.s_4 = self.smoothing_ndk * (self.b + 1/self.b) * sqrt(3) 
        self.s_11_no_rej = self.smoothing_ndk * (self.b + 1/self.b) * sqrt((self.b**(2*self.l) - 1)/(self.b**2 - 1)*4*self.w**2 + 3*norm_Ri**2)

        self.s_11 = max(sqrt(pi / log(2)) * (norm_Si_m + sqrt(self.d * self.n)), self.s_11_no_rej)
        self.s_3 = max(sqrt(pi / log(2)) * (norm_Si_m + sqrt(self.d * self.n)), self.s_3_no_rej)

        # Computing rejection sampling parameters for security proof
        self.alpha_11 = self.s_11 / (norm_Si_m + sqrt(self.d * self.n))
        self.alpha_12 = self.s_3 / (norm_Si_m + sqrt(self.d * self.n))
        self.M_11 = exp(pi / self.alpha_11 ** 2)
        self.M_12 = exp(pi / self.alpha_12 ** 2)

        # Computing M-SIS security for type I+II forgeries
        # Square verification bounds
        self.B_11_s = floor(c_star(self.d * self.n, self.sec + 3) ** 2 * self.s_11 ** 2 * (self.d * self.n))
        self.B_11 = sqrt(self.B_11_s)
        self.B_12_s = floor(c_star(self.d * self.n, self.sec + 3) ** 2 * self.s_3 ** 2 * (self.d * self.n))
        self.B_12 = sqrt(self.B_12_s)

        self.B_11_prime_s = floor((self.B_11 + sqrt(self.d * self.n)) ** 2)
        self.B_11_prime = sqrt(self.B_11_prime_s)
        self.B_12_prime_s = floor((self.B_12 + sqrt(self.d * self.n)) ** 2)
        self.B_12_prime = sqrt(self.B_12_prime_s)

        self.B_2_s = floor(c_star((self.k-self.l) * self.d * self.n, self.sec + 3) ** 2 * self.s_4 ** 2 * ((self.k-self.l) * self.d * self.n))
        self.B_2 = sqrt(self.B_2_s)

        self.B_3_s = floor(c_star((self.k-self.l) * self.n, self.sec + 3) ** 2 * self.s_4 ** 2 * ((self.k-self.l) * self.n))
        self.B_3 = sqrt(self.B_3_s)

        ### Efficiency

        # Size of public key: |pk| = |B| (+ seed)
        self.pk_bitsize = self.d * (self.k-self.l) * self.d * self.n * ceil(log2(self.q)) + 256

        # Size of secret key: |sk| = |R| (perturbation sampling material not included)
        self.sk_bitsize = 2 * self.d * (self.k-self.l) * self.d * self.n * ceil(log2(3))

        # Size of signature: |sig| = |tag| + |v_{1,2}| + |v_2| + |v_3|
        self.tag_bitsize    = self.n
        self.s_bitsize      = 2 * self.n * self.m
        self.v_11_bitsize   = ceil(self.n * self.d * (1/2 + log2(self.s_11)))
        self.v_12_bitsize   = ceil(self.n * self.d * (1/2 + log2(self.s_3)))
        self.v_2_bitsize    = ceil((self.k-self.l) * self.d * self.n * (1/2 + log2(self.s_4)))
        self.v_3_bitsize    = ceil((self.k-self.l) * self.n * (1/2 + log2(self.s_4)))
        
        self.sig_bitsize    = self.tag_bitsize + self.v_12_bitsize + self.v_2_bitsize + self.v_3_bitsize       
    
    def __repr__(self):
        """
        Printing a Join_Parameters object
        """
        tmp = '\n[+] EPID Join Parameters\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Security parameter', 'λ', self.sec)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Ring degree of Z[X]/(X^n + 1)', 'n', self.n)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Module rank', 'd', self.d)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Modulus', 'q', self.q)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Gadget dimension', 'k', self.k)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Gadget base', 'b', self.b)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gadget sampling width', 's_G', self.s_G)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Preimage sampling width 1', 's_1', self.s_1_no_rej)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Preimage sampling width 2', 's_2', self.s_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Preimage sampling width 3', 's_3', self.s_3_no_rej)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Preimage sampling width 4 (v_2,v_3)', 's_4', self.s_4)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Final preimage sampling width v_11', 's_11', self.s_11)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Final preimage sampling width v_12', 's_3', self.s_3)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Preimage sampling width v_2, v_3', 's_4', self.s_4)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Hamming weights of tags', 'w', self.w)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack (security proof)', 'α_11', self.alpha_11)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack (security proof)', 'α_12', self.alpha_12)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate (security proof)', 'M_11', self.M_11)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate (security proof)', 'M_12', self.M_12)
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Maximal number of queries', 'Q_join', floor(log2(self.Q_join)))
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Smoothing loss', 'ε', LOG2_EPS)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Smoothing of Z^(ndk)', 'η(ndk)', self.smoothing_ndk)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Signature verification bound 11', 'B_11\'', self.B_11)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Signature verification bound 12', 'B_12\'', self.B_12)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Signature verification bound 11 (hiding)', 'B_11', self.B_11_prime)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Signature verification bound 12 (hiding)', 'B_12', self.B_12_prime)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Signature verification bound 2', 'B_2', self.B_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Signature verification bound 3', 'B_3', self.B_3)
        tmp += '\n[+] Signature Estimated Performance (KB)\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Public key size (KB)', '|pk|', self.pk_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Secret key size (KB)', '|sk|', self.sk_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Tag size (B)', '|tag|', self.tag_bitsize / 2 ** 3.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('v_{1,2} size (B)', '|v_{1,2}|', self.v_12_bitsize / 2 ** 3.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('v_2 size (B)', '|v_2|', self.v_2_bitsize / 2 ** 3.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('v_3 size (B)', '|v_3|', self.v_3_bitsize / 2 ** 3.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Overall Signature size (B)', '|sig|', self.sig_bitsize / 2 ** 3.)
        return tmp

class Sign_Parameters:
    """
    Main class containing all the parameters for the 
    signature scheme. 
    """

    def __init__(self, target_bitsec:int, n1:int, N:int):
        """
        Computing all the signature parameters
        - input:
            (int)   target_bitsec   -- Target bit security or security parameter
            (int)   n1              -- Ring degree for non-revocation
            (int)   N               -- Maximal size of SRL
        """
        ### Parameters

        # Security parameter
        self.sec = target_bitsec

        # Degree of the ring R1 = Z[X]/<X^n1 + 1>
        self.n = n1

        # Maximal number of EPID signature queries (hardcoded)
        self.Q_sign = 2 ** 32

        # Maximal size of SRL
        self.N = N

        # Number of R-LWE samples
        self.m = self.n * (4 * self.Q_sign + Q_H1)

        # Finding minimum error bound to avoid algebraic attacks
        eta = 1
        while comb(self.n + 2*eta + 1, 2*eta + 1) < self.m*self.n:
            eta += 1
        self.eta = eta

        # Smoothing parameter for Falcon signatures
        self.eps = 2 ** (-(self.sec + 3 + log2(3 * self.N * self.Q_sign)))
        self.log2_eps = -(self.sec + 3 + log2(3 * self.N * self.Q_sign))
        self.smoothing_2n = sqrt((log(4 * self.n) - self.log2_eps * log(2)) / pi)

        # Gaussian tailcut
        self.tailcut = c_star(2*self.n, 13) # tail bound with probability 1/2^13

        # NTRU trapdoor quality (hardcoded)
        self.alpha = 1.17

        # Searching for minimal modulus p
        p_min = 16 * self.alpha**2 * self.tailcut**2 * self.smoothing_2n**2 * self.n**2 * (1 + 3*self.eta**2)
        p = nextprime(ceil(p_min * 1.1))
        sigma_F = self.smoothing_2n * self.alpha * sqrt(p)
        beta = sqrt(2) * (self.tailcut * sigma_F * sqrt(2*self.n)) * sqrt((1 + 3*self.eta**2) * self.n)
        while log2(self.N) + self.n * log2((2*beta+1)/p) > -(self.sec + 1) or p % 8 != 5:
            p = nextprime(p)
            sigma_F = self.smoothing_2n * self.alpha * sqrt(p)
            beta = sqrt(2) * (self.tailcut * sigma_F * sqrt(2*self.n)) * sqrt((1 + 3*self.eta**2) * self.n)
        self.p = p
        self.sigma_F = sigma_F
        self.beta = beta 

        self.beta_F = self.tailcut * self.sigma_F * sqrt(2*self.n)

        self.sigma_fg = self.alpha * sqrt(self.p * pi / self.n)

        # Correctness error
        self.correctness_error = self.N * ((2 * self.eta + 1) / self.p)**(self.n) + self.N * ((2*self.beta + 1)/self.p)**self.n
        self.log_correctness_error = log2(self.correctness_error)
    
        ### Efficiency

        # Size of seed
        self.seed_bitsize = 256

        # Size of uniform elements (h, tag, t)
        self.falcon_key_bitsize = self.n * ceil(log2(self.p))
        self.tag_bitsize = 2 * self.n * ceil(log2(self.p))
        self.token_bitsize = self.n * ceil(log2(self.p))
        self.c_bitsize = self.n * ceil(log2(self.p))
        self.unif_bitsize = self.falcon_key_bitsize + self.tag_bitsize + self.token_bitsize + self.c_bitsize

        # Size of revocation tokens: x_{i,2}
        self.single_falcon_token = ceil(self.n * (1/2 + log2(self.sigma_F))) # rANS encoding
        self.all_falcon_tokens = self.N * ceil(self.n * (1/2 + log2(self.sigma_F)))

    def __repr__(self):
        """
        Printing a Sign_Parameters object
        """
        tmp = '\n[+] EPID Sign Parameters\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Security parameter', 'λ', self.sec)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Ring degree of R1 = Z[X]/(X^n1 + 1)', 'n1', self.n)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Modulus', 'p', self.p)
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Maximal number of EPID queries', 'Q_sign', floor(log2(self.Q_sign)))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Maximal number of revoked signatures', 'N_SRL', self.N)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('R-LWE error bound', 'η', self.eta)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Falcon.KeyGen quality', 'α', self.alpha)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Falcon.KeyGen Gaussian width', 'σ_{f,g}', self.sigma_fg)
        tmp += '| {:60s} | {:^10s} | 2^{:<17.3f} |\n'.format('Smoothing loss', 'ε_F', self.log2_eps)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Smoothing of Z^(2.n1)', 'η(2.n1)', self.smoothing_2n)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Falcon.SamplePre Gaussian width', 'σ_F', self.sigma_F)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian tailcut', 't', self.tailcut)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Falcon.SamplePre verification bound', 'β_F', self.beta_F)
        tmp += '\n[+] Correctness\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Revocation correctness bound', 'β', self.beta)
        tmp += '| {:60s} | {:^10s} | 2^{:<17.3f} |\n'.format('Correctness error', 'ε_cor', self.log_correctness_error)
        tmp += '\n[+] Estimated Performance (KB)\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Seed size (B)', '|seed_rev|', self.seed_bitsize / 2 ** 3.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Falcon key size (KB)', '|h|', self.falcon_key_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Revocation tag size (KB)', '|tag|', self.tag_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Revocation token size (KB)', '|t|', self.token_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Single Falcon token size (KB)', '|x_{i,2}|', self.single_falcon_token / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('All Falcon tokens size (KB)', 'N|x_{i,2}|', self.all_falcon_tokens / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Overall non-revocation proof size (KB)', '', (self.all_falcon_tokens + self.unif_bitsize + self.seed_bitsize) / 2 ** 13.)
        return tmp

class Issue_ZKP_Parameters:
    """
    Main class containing all the parameters for the 
    zero-knowledge proof system (Show protocol). 
    """

    def __init__(self, target_bitsec:int, n:int, d:int, m_2:int, q_1_start:int, gamma:int, D:int, join, bimodal=True, compression=True, garbage=True):
        """
        Computing all the zero-knowledge argument parameters
        - input:
            (int)   target_bitsec   -- Target bit security or security parameter
            (int)   n               -- Ring degree
            (int)   d               -- Module rank
            (int)   m_2             -- Commitment randomness dimension
            (int)   q_1_start       -- Starting search modulus (q_1 largest adequately splitted prime below q_1_start)
            (int)   gamma           -- Compression parameter for commitment w
            (int)   D               -- Compression parameter for commitment t_A
            (Join_Parameters) join  -- Join parameters
        - output:
            Show_ZKP_Parameters object with the following attributes
                [+] Parameters
                    (int)   sec     -- Target bit security or security parameter
                    (int)   n       -- Ring degree
                    (int)   d       -- Module rank
                    (int)   q_1     -- Modulus factor
                    (int)   q_2     -- Second modulus factor (signature modulus)
                    (int)   q_min   -- Smallest modulus factor
                    (int)   q       -- Modulus
                    (int)   l       -- Parameter for soundness amplification
                    (int)   m_1     -- Dimension of witness
                    (int)   m_2     -- Dimension of ABDLOP commitment randomness
                    (int)   xi_s2   -- Infinity norm of ABDLOP commitment randomness
                    (int)   rho     -- Infinity norm of challenges
                    (int)   eta     -- Manhattan-like norm of challenges
                    (int)   challenge_space_size -- Size of challenge space
                    (int)   gamma   -- Compression parameter for commitment w
                    (int)   D       -- Compression parameter for commitment t_A
                    For x = 1, 2, 3
                        (flt)   M_x         -- Rejection sampling repetition rate for z_x
                        (flt)   log_eps_x   -- Rejection sampling (log) loss for z_x
                        (flt)   alpha_x     -- Rejection sampling slack for z_x
                        (flt)   s_x         -- Gaussian width for y_x
                    (flt)   bound_witness -- Euclidean norm bound on the witness
                    (flt)   B_arp     -- Euclidean norm bound from approximate range proofs
                [+] Zero-Knowledge Security
                    (int)   mlwe_blocksize  -- Required BKZ blocksize
                    (flt)   mlwe_rhf        -- Root Hermite Factor
                    (int)   mlwe_coresvp_c  -- Classical hardness bound (-log)
                    (int)   mlwe_coresvp_q  -- Quantum hardness bound (-log)
                [+] Soundness Security
                    (flt)   msis_beta       -- M-SIS Euclidean norm bound
                    (int)   msis_subdim     -- Optimal M-SIS subdimension
                    (flt)   msis_rhf        -- Root Hermite Factor
                    (int)   msis_coresvp_c  -- Classical hardness bound (-log)
                    (int)   msis_coresvp_q  -- Quantum hardness bound (-log)
                    (flt)   soundness_error -- Soundness error
                [+] Sizes
                    (int)   incompressible_bitsize  -- Bitsize of incompressible elements (in R_q)
                    (int)   compressible_bitsize    -- Bitsize of compressible elements (Gaussians)
                    (int)   challenge_bitsize       -- Bitsize of challenge (c)
                    (int)   proof_bitsize           -- Bitsize of proof (π)
        """
        ### Parameters

        # Security parameter
        self.sec = target_bitsec

        # Degree of the ring R'' = Z[X]/<X^n' + 1>
        self.n = n

        # M-SIS module rank 
        self.d = d

        # # Number of splitting factors for modulus (hardcoded)
        self.kappa = 2

        # Finding the largest prime modulus splitting in kappa factors below q_start and such that a divisor of q-1 is close to gamma
        self.q_1_start = q_1_start
        self.gamma_start = gamma
        if compression:
            found_q1_gamma = False
            q_1 = q_1_start + 1
            while not(found_q1_gamma):
                q_1 = prevprime(q_1)
                while q_1 % 8 != 5:
                    q_1 = prevprime(q_1)
                q = join.q * q_1
                divs = divisors(q-1)
                for div in divs:
                    if (gamma <= div <= 5*gamma/4) and (div % 2 == 0): # find even divisor closest to gamma (not larger than 5.gamma/4)
                        self.gamma = div
                        found_q1_gamma = True 
                        break
            # Commitment compression
            self.D = D 
        else:
            self.gamma = 0
            self.D = 0
            q_1 = prevprime(q_1_start + 1)
            while (q_1%(4*self.kappa) != 2*self.kappa + 1) or (q_1 < (2*sqrt(self.kappa)) ** self.kappa):
                q_1 = prevprime(q_1)
        self.q_1 = q_1
        self.q_2 = join.q
        self.q = self.q_1 * join.q
        self.q_min = min(self.q_1, join.q)

        if garbage:
            # Repetition for soundness amplification
            l = ceil(self.sec / log2(self.q_min))
            self.l = ceil(l/2)
        else:
            self.l = ceil(self.sec / log2(self.q_min))

        # Infinity norm bound on the challenges
        self.rho = ceil(1/2 * (2 ** (2*(self.sec + 1)/self.n) - 1))

        # Manhattan-like norm bound on the challenges (hardcoded)
        self.eta = {64:93, 128:42, 256:37, 512:57, 1024:84}[self.n]

        # Size of challenge space
        self.challenge_space_size = (2 * self.rho + 1) ** (self.n // 2) / 2

        # Subring gap
        self.k = join.n // self.n

        # Witness dimension
        self.m_1 = 2 * join.d * self.k # commitment randomness r (binary)
        self.m_1 += join.m * self.k + 1# secret key s + norm bound of sqrt(nm)
        if bimodal:
            self.m_1 += 1 # bimodal bit

        # Commitment randomness dimension and infinity norm bound (hardcoded)
        self.m_2 = m_2
        self.xi_s2 = 1

        # Bound on Euclidean norm of the witness
        self.bound_witness = sqrt(self.n * self.m_1)

        # Rejection sampling parameters (hardcoded)
        self.M_1 = sqrt(2)
        self.M_2 = sqrt(2)
        self.M_3 = sqrt(2)
        if bimodal:
            self.eps_1 = 0
            self.eps_2 = 0
            self.eps_3 = 0
            self.alpha_1 = sqrt(pi/log(self.M_1))
            self.alpha_2 = sqrt(pi/log(self.M_2))
            self.alpha_3 = sqrt(pi/log(self.M_3))
        else:
            self.eps_1 = 2**(-130)
            self.eps_2 = 2**(-130)
            self.eps_3 = 2**(-130)
            self.alpha_1 = sqrt(pi)/log(self.M_1) * (sqrt(log(1/self.eps_1) + log(self.M_1)) + sqrt(log(1/self.eps_1)))
            self.alpha_2 = sqrt(pi)/log(self.M_2) * (sqrt(log(1/self.eps_2) + log(self.M_2)) + sqrt(log(1/self.eps_2)))
            self.alpha_3 = sqrt(pi)/log(self.M_3) * (sqrt(log(1/self.eps_3) + log(self.M_3)) + sqrt(log(1/self.eps_3)))

        # Gaussian widths
        self.s_1 = self.alpha_1 * self.eta * self.bound_witness
        self.s_2 = self.alpha_2 * self.eta * self.xi_s2 * sqrt(self.n * self.m_2)
        self.s_3 = self.alpha_3 * sqrt(337) * self.bound_witness

        # Checking approximate range proofs bounds
        self.B_256_s = floor(c_star(256, self.sec + 3) ** 2 * self.s_3 ** 2 * 256)
        self.B_256 = sqrt(self.B_256_s)
        self.B_arp = self.B_256 * 2/sqrt(26)
        self.cond_1_bound = join.m*join.n # Lower bound -q < -B^2
        self.cond_2_bound = 41 * self.n * self.m_1 * self.B_arp # Condition for modular JL bound for ARP bound
        self.cond_3_bound = self.B_arp**2 - join.m*join.n # Upper bound (2/root(26) * B_e)^2 - B^2 < q
        self.cond_4_bound = self.B_arp**2 + self.B_arp * sqrt(self.n*(self.m_1-join.m * self.k - 1)) # bound for proving witness binary
        x = (self.q_1*pow(self.q_1, -1, self.q_2) - self.q_2*pow(self.q_2, -1, self.q_1)) % self.q
        if x > self.q/2: x -= self.q
        self.cond_5_bound = abs(x)

        assert (self.q > self.cond_1_bound) and (self.q > self.cond_2_bound) and (self.q > self.cond_3_bound) and (self.q > self.cond_4_bound) and (self.cond_5_bound > self.B_arp)

        # Square Verification bounds
        self.B_1_s = 4 * floor(c_star(self.m_1 * self.n, self.sec + 3) ** 2 * self.s_1 ** 2 * (self.m_1 * self.n))
        if self.D != 0 and self.gamma != 0:
            self.B_2_s = floor((2 * sqrt(floor(c_star(self.m_2 * self.n, self.sec + 3) ** 2 * self.s_2 ** 2 * (self.m_2 * self.n))) + (2**self.D * self.eta + self.gamma)*sqrt(self.n*self.d)) ** 2)
        else:
            self.B_2_s = 4 * floor(c_star(self.m_2 * self.n, self.sec + 3) ** 2 * self.s_2 ** 2 * (self.m_2 * self.n))

        ### Soundness (without MSIS yet)
        self.pre_soundness_error = self.q_min ** (-self.n/self.kappa) + 2 / self.challenge_space_size 
        if garbage:
            self.pre_soundness_error += self.q_min ** (-2*self.l)
        else:
            self.pre_soundness_error += self.q_min ** (-self.l)

        ### Efficiency

        # CRS size
        ajtai_crs_size = self.d * (self.m_1 + self.m_2) * (self.n * ceil(log2(self.q)))
        bdlop_crs_size = (256 / self.n + self.l + 1 + 1) * self.m_2 * (self.n * ceil(log2(self.q)))
        self.crs_size  = ajtai_crs_size + bdlop_crs_size

        # Proof size
        self.size_z1 = ceil(self.n * self.m_1 * (1/2 + log2(self.s_1)))
        self.size_z2 = ceil(self.n * (self.m_2-(self.d if self.D != 0 else 0)) * (1/2 + log2(self.s_2)))
        self.size_z3 = ceil(256 * (1/2 + log2(self.s_3)))
        self.size_c  = self.n * ceil(log2(2 * self.rho + 1))
        self.size_tA = self.n * self.d * (ceil(log2(self.q)) - self.D)
        self.size_hints = ceil(self.n * self.d * (2.25 if self.D != 0 else 0))
        self.size_tB = self.n * (256 / self.n + self.l) * ceil(log2(self.q)) 
        self.size_h  = self.n * self.l * ceil(log2(self.q))
        self.size_t1 = self.n * ceil(log2(self.q))

        # Size of incompressible elements (those uniform in R_q)
        self.incompressible_bitsize = self.size_tA + self.size_hints + self.size_tB + self.size_h + self.size_t1

        # Size of compressible elements (those Gaussians): 
        self.compressible_bitsize = self.size_z1 + self.size_z2 + self.size_z3

        # Size of proof
        self.proof_bitsize = self.incompressible_bitsize + self.compressible_bitsize + self.size_c
    
    def __repr__(self):
        """
        Printing a Issue_ZKP_Parameters object
        """
        tmp = '\n[+] ISSUANCE ZERO-KNOWLEDGE PROOF PARAMETERS\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Security parameter', 'λ', self.sec)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Subring degree of Z[X]/(X^n + 1)', 'n', self.n)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Subring gap factor (n_signature / n_proof)', 'k', self.k)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Module rank', 'd', self.d)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Modulus factor', 'q_1', self.q_1)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Smallest modulus factor', 'q_min', self.q_min)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Modulus', 'q', self.q)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Parameter for soundness amplification', 'l', self.l)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Dimension of witness', 'm_1', self.m_1)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Dimension of ABDLOP commitment randomness', 'm_2', self.m_2)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Infinity norm of commitment randomness', 'ξ', self.xi_s2)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Infinity norm of challenges', 'ρ', self.rho)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Manhattan-like norm of challenges', 'η', self.eta)
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Size of challenge space', '|C|', floor(log2(self.challenge_space_size)))        
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Compression parameter 1', 'gamma', self.gamma)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Compression parameter 2', 'D', self.D)        
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate 1', 'M_1', self.M_1)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate 2', 'M_2', self.M_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate 3', 'M_3', self.M_3)
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Rejection sampling loss 1', 'ε_1', 0 if self.eps_1 == 0 else int(log2(self.eps_1)))
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Rejection sampling loss 2', 'ε_2', 0 if self.eps_2 == 0 else int(log2(self.eps_2)))
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Rejection sampling loss 3', 'ε_3', 0 if self.eps_3 == 0 else int(log2(self.eps_3)))
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack 1 (security proof)', 'α_1', self.alpha_1)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack 2 (security proof)', 'α_2', self.alpha_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack 3 (security proof)', 'α_3', self.alpha_3)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian width for y_1', 'σ_1', self.s_1)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian width for y_2', 'σ_2', self.s_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian width for y_3', 'σ_3', self.s_3)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Euclidean norm bound on the witness', 'B', self.bound_witness)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Norm bound from approximate range proof', 'B_arp', self.B_arp)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 1: B_i^2', 'Cond. 1', floor(self.cond_1_bound))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 2: 41*n*m_1*B_arp', 'Cond. 2', floor(self.cond_2_bound))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 3: B_arp^2 - B_i^2', 'Cond. 3', floor(self.cond_3_bound))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 4: for binary r_1,r_2', 'Cond. 4', floor(self.cond_4_bound))
        tmp += '| {:60s} | {:^10s} | 2^{:<18.5f} |\n'.format('(Pre) Soundness error', 'δ_s', log2(self.pre_soundness_error))
        tmp += '\n[+] Proof Estimated Performance (KB)\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Common Random String (KB)', '|crs|', self.crs_size / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Incompressible elements (KB)', '|π_1|', self.incompressible_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Compressible elements (KB)', '|π_2|', self.compressible_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Challenge (KB)', '|π_3|', self.size_c / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Total proof bitsize (KB)', '|π|', self.proof_bitsize / 2 ** 13.)
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of z1 (KB)', '|z_1|', self.size_z1 / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of z2 (KB)', '|z_2|', self.size_z2 / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of z3 (KB)', '|z_3|', self.size_z3 / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of c (KB)', '|c|', self.size_c / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of tA (KB)', '|tA|', self.size_tA / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of compression hints (KB)', '|hints|', self.size_hints / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of tB (KB)', '|tB|', self.size_tB / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of h (KB)', '|h|', self.size_h / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of t1 (KB)', '|t1|', self.size_t1 / 2 ** 13.)
        return tmp

class Show_ZKP_Parameters:
    """
    Main class containing all the parameters for the 
    zero-knowledge proof system (Show protocol). 
    """

    def __init__(self, target_bitsec:int, n:int, d:int, m_2:int, q_1_start:int, gamma:int, D:int, join, sign, prove1, bimodal=True, compression=True, garbage=True):
        """
        Computing all the zero-knowledge argument parameters
        - input:
            (int)   target_bitsec   -- Target bit security or security parameter
            (int)   n               -- Ring degree
            (int)   d               -- Module rank
            (int)   m_2             -- Commitment randomness dimension
            (int)   q_1_start       -- Starting search modulus (q_1 largest adequately splitted prime below q_1_start)
            (int)   gamma           -- Compression parameter for commitment w
            (int)   D               -- Compression parameter for commitment t_A
            (Join_Parameters) join  -- Join parameters
            (Sign_Parameters) sign  -- Sign parameters
            (Issue_ZKP_Parameters) prove1  -- Prove1 parameters
        - output:
            Show_ZKP_Parameters object with the following attributes
                [+] Parameters
                    (int)   sec     -- Target bit security or security parameter
                    (int)   n       -- Ring degree
                    (int)   d       -- Module rank
                    (int)   q_1     -- Modulus factor
                    (int)   q_2     -- Second modulus factor (signature modulus)
                    (int)   q_min   -- Smallest modulus factor
                    (int)   q       -- Modulus
                    (int)   l       -- Parameter for soundness amplification
                    (int)   m_1     -- Dimension of witness
                    (int)   m_2     -- Dimension of ABDLOP commitment randomness
                    (int)   xi_s2   -- Infinity norm of ABDLOP commitment randomness
                    (int)   rho     -- Infinity norm of challenges
                    (int)   eta     -- Manhattan-like norm of challenges
                    (int)   challenge_space_size -- Size of challenge space
                    (int)   gamma   -- Compression parameter for commitment w
                    (int)   D       -- Compression parameter for commitment t_A
                    For x = 1, 2, 3
                        (flt)   M_x         -- Rejection sampling repetition rate for z_x
                        (flt)   log_eps_x   -- Rejection sampling (log) loss for z_x
                        (flt)   alpha_x     -- Rejection sampling slack for z_x
                        (flt)   s_x         -- Gaussian width for y_x
                    (flt)   bound_witness -- Euclidean norm bound on the witness
                    (flt)   B_arp     -- Euclidean norm bound from approximate range proofs
                [+] Zero-Knowledge Security
                    (int)   mlwe_blocksize  -- Required BKZ blocksize
                    (flt)   mlwe_rhf        -- Root Hermite Factor
                    (int)   mlwe_coresvp_c  -- Classical hardness bound (-log)
                    (int)   mlwe_coresvp_q  -- Quantum hardness bound (-log)
                [+] Soundness Security
                    (flt)   msis_beta       -- M-SIS Euclidean norm bound
                    (int)   msis_subdim     -- Optimal M-SIS subdimension
                    (flt)   msis_rhf        -- Root Hermite Factor
                    (int)   msis_coresvp_c  -- Classical hardness bound (-log)
                    (int)   msis_coresvp_q  -- Quantum hardness bound (-log)
                    (flt)   soundness_error -- Soundness error
                [+] Sizes
                    (int)   incompressible_bitsize  -- Bitsize of incompressible elements (in R_q)
                    (int)   compressible_bitsize    -- Bitsize of compressible elements (Gaussians)
                    (int)   challenge_bitsize       -- Bitsize of challenge (c)
                    (int)   proof_bitsize           -- Bitsize of proof (π)
        """
        ### Parameters

        # Security parameter
        self.sec = target_bitsec

        # Degree of the ring R'' = Z[X]/<X^n' + 1>
        self.n = n

        # M-SIS module rank 
        self.d = d

        # # Number of splitting factors for modulus (hardcoded)
        self.kappa = join.kappa # 2

        if compression:
            # Finding the largest prime modulus splitting in kappa factors below q_start and such that a divisor of q-1 is close to gamma
            found_q_gamma = False
            q_join = join.q - 1
            while not(found_q_gamma):
                q_join = nextprime(q_join)
                while q_join % 8 != 5:
                    q_join = nextprime(q_join)
                q = q_join * sign.p 
                divs = divisors(q - 1)
                for div in divs:
                    if (gamma <= div <= 5*gamma/4) and (div % 2 == 0): # find even divisor closest to gamma (not larger than 5.gamma/4)
                        self.gamma = div
                        found_q_gamma = True 
                        break
            # Commitment compression
            self.D = D 
        else:
            self.gamma = 0
            self.D = 0
            q_join = join.q
        self.q_1 = q_join
        self.q_2 = sign.p 
        self.q = self.q_1 * self.q_2
        self.q_min = min(self.q_1, self.q_2)

        # update join and prove1 parameters with new modulus q_join
        self.join_pms = Join_Parameters(target_bitsec=join.sec, n1=join.n*join.m, n2=join.n, d=join.d, l=join.l, q_start=q_join)
        self.prove1_pms = Issue_ZKP_Parameters(target_bitsec=prove1.sec, n=prove1.n, d=prove1.d, m_2=prove1.m_2, q_1_start=prove1.q_1_start, gamma=prove1.gamma_start, D=prove1.D, join=self.join_pms, bimodal=ZK_OPTIMIZATIONS, compression=ZK_OPTIMIZATIONS, garbage=ZK_OPTIMIZATIONS)

        if garbage:
            # Repetition for soundness amplification
            l = ceil(self.sec / log2(self.q_min))
            self.l = ceil(l/2)
        else:
            self.l = ceil(self.sec / log2(self.q_min))

        # Infinity norm bound on the challenges
        self.rho = ceil(1/2 * (2 ** (2*(self.sec + 1)/self.n) - 1))

        # Manhattan-like norm bound on the challenges (hardcoded)
        self.eta = {64:93, 128:42, 256:37, 512:57, 1024:84}[self.n]

        # Size of challenge space
        self.challenge_space_size = (2 * self.rho + 1) ** (self.n // 2) / 2

        # Subring gap
        self.k13 = sign.n // self.n
        self.k23 = join.n // self.n

        # Witness dimension
        self.m_1 = join.d * self.k23 + 1 # v_11 (+ a_11 for four-square norm proof)
        self.m_1 += join.d * self.k23 + 1 # v_12 (+ a_12 for four-square norm proof)
        self.m_1 += join.d * (join.k - join.l) * self.k23 + 1 # v_2 (+ a_2 for four-square norm proof)
        self.m_1 += (join.k - join.l) * self.k23 + 1 # v_3 (+ a_3 for four-square norm proof)
        self.m_1 += self.k23 # tag
        self.m_1 += self.k13 + 1 # secret key s
        self.m_1 += 2 * self.k13 + 1 # tag error e (+ 1 element for four-square norm proof [norm <= eta*sqrt(2*n)])
        self.m_1 += self.k13 + 1 # token error e' (+ 1 element for four-square norm proof [norm <= eta*sqrt(n)])
        self.m_1 += self.k13 + 1 # error in c (+ 1 element for four-square norm proof [norm <= eta*sqrt(n)])
        if bimodal:
            self.m_1 += 1 # bimodal bit

        # Commitment randomness dimension and infinity norm bound (hardcoded)
        self.m_2 = m_2
        self.xi_s2 = 1

        # Bound on Euclidean norm of the witness
        # B_j_sq = floor(3*sign.n/4 * (sign.n + 1 + 2*sign.eta/sign.p)**2)
        self.bound_witness =  sqrt(join.B_11_prime_s + join.B_12_prime_s + join.B_2_s + join.B_3_s + join.w + sign.n + 3*sign.eta**2*sign.n + sign.eta**2*sign.n + (1 if bimodal else 0))
        # self.bound_arp =  sqrt(self.bound_witness**2 + B_j_sq)

        # Rejection sampling parameters (hardcoded)
        self.M_1 = sqrt(2)
        self.M_2 = sqrt(2)
        self.M_3 = sqrt(2)
        if bimodal:
            self.eps_1 = 0
            self.eps_2 = 0
            self.eps_3 = 0
            self.alpha_1 = sqrt(pi/log(self.M_1))
            self.alpha_2 = sqrt(pi/log(self.M_2))
            self.alpha_3 = sqrt(pi/log(self.M_3))
        else:
            self.eps_1 = 2**(-130)
            self.eps_2 = 2**(-130)
            self.eps_3 = 2**(-130)
            self.alpha_1 = sqrt(pi)/log(self.M_1) * (sqrt(log(1/self.eps_1) + log(self.M_1)) + sqrt(log(1/self.eps_1)))
            self.alpha_2 = sqrt(pi)/log(self.M_2) * (sqrt(log(1/self.eps_2) + log(self.M_2)) + sqrt(log(1/self.eps_2)))
            self.alpha_3 = sqrt(pi)/log(self.M_3) * (sqrt(log(1/self.eps_3) + log(self.M_3)) + sqrt(log(1/self.eps_3)))

        # Gaussian width
        self.s_1 = self.alpha_1 * self.eta * self.bound_witness
        self.s_2 = self.alpha_2 * self.eta * self.xi_s2 * sqrt(self.n * self.m_2)
        self.s_3 = self.alpha_3 * sqrt(337) * self.bound_witness

        # Checking approximate range proofs bounds
        self.B_256_s = floor(c_star(256, self.sec + 3) ** 2 * self.s_3 ** 2 * 256)
        self.B_256 = sqrt(self.B_256_s)
        self.B_arp = self.B_256 * 2/sqrt(26)
        self.cond_1_bound = max(join.B_11_prime_s, join.B_12_prime_s, join.B_2_s, join.B_3_s, join.w, sign.n, 2*sign.eta**2*sign.n, 1) # Lower bound -q < -B^2
        self.cond_2_bound = 41 * self.n * self.m_1 * self.B_arp # Condition for modular JL bound for ARP bound
        self.cond_3_bound = self.B_arp**2 - min(join.B_11_prime_s, join.B_12_prime_s, join.B_2_s, join.B_3_s, join.w, sign.n, 2*sign.eta**2*sign.n, 1) # Upper bound (2/root(26) * B_e)^2 - B^2 < q
        self.cond_4_bound = join.w + sqrt(join.w*self.n*self.k23) # bound for proving tag binary
        x = (self.q_1*pow(self.q_1, -1, self.q_2) - self.q_2*pow(self.q_2, -1, self.q_1)) % self.q
        if x > self.q/2: x -= self.q
        self.cond_5_bound = abs(x)
        assert (self.q > self.cond_1_bound) and (self.q > self.cond_2_bound) and (self.q > self.cond_3_bound) and (self.q > self.cond_4_bound) and (self.cond_5_bound > self.B_arp)

        # Square Verification bounds
        self.B_1_s = 4 * floor(c_star(self.m_1 * self.n, self.sec + 3) ** 2 * self.s_1 ** 2 * (self.m_1 * self.n))
        if self.D != 0 and self.gamma != 0:
            self.B_2_s = floor((2 * sqrt(floor(c_star(self.m_2 * self.n, self.sec + 3) ** 2 * self.s_2 ** 2 * (self.m_2 * self.n))) + (2**self.D * self.eta + self.gamma)*sqrt(self.n*self.d)) ** 2)
        else:
            self.B_2_s = 4 * floor(c_star(self.m_2 * self.n, self.sec + 3) ** 2 * self.s_2 ** 2 * (self.m_2 * self.n))

        ### Soundness (without MSIS hardness yet)
        self.pre_soundness_error = self.q_min ** (-self.n/2) + 2 / self.challenge_space_size
        if garbage:
            self.pre_soundness_error += self.q_min ** (-2*self.l)
        else:
            self.pre_soundness_error += self.q_min ** (-self.l)

        ### Efficiency

        # CRS size
        ajtai_crs_size = self.d * (self.m_1 + self.m_2) * (self.n * ceil(log2(self.q)))
        bdlop_crs_size = (256 / self.n + self.l + 1 + 1) * self.m_2 * (self.n * ceil(log2(self.q)))
        self.crs_size  = ajtai_crs_size + bdlop_crs_size

        # Proof size
        self.size_z1 = ceil(self.n * self.m_1 * (1/2 + log2(self.s_1)))
        self.size_z2 = ceil(self.n * (self.m_2-(self.d if self.D != 0 else 0)) * (1/2 + log2(self.s_2)))
        self.size_z3 = ceil(256 * (1/2 + log2(self.s_3)))
        self.size_c  = self.n * ceil(log2(2 * self.rho + 1))
        self.size_tA = self.n * self.d * (ceil(log2(self.q)) - self.D)
        self.size_hints = ceil(self.n * self.d * (2.25 if self.D != 0 else 0))
        self.size_tB = self.n * (256 / self.n + self.l) * ceil(log2(self.q))
        self.size_h  = self.n * self.l * ceil(log2(self.q))
        self.size_t1 = self.n * ceil(log2(self.q))

        # Size of incompressible elements (those uniform in R_q)
        self.incompressible_bitsize = self.size_tA + self.size_hints + self.size_tB + self.size_h + self.size_t1

        # Size of compressible elements (those Gaussians): 
        self.compressible_bitsize = self.size_z1 + self.size_z2 + self.size_z3

        # Size of proof
        self.proof_bitsize = self.incompressible_bitsize + self.compressible_bitsize + self.size_c
    
    def __repr__(self):
        """
        Printing a Show_ZKP_Parameters object
        """
        tmp = '\n[+] SHOW ZERO-KNOWLEDGE PROOF PARAMETERS\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Security parameter', 'λ', self.sec)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Subring degree of Z[X]/(X^n + 1)', 'n', self.n)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Subring gap factor (n1 / n_proof)', 'k13', self.k13)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Subring gap factor (n2 / n_proof)', 'k23', self.k23)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Module rank', 'd', self.d)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Modulus factor', 'q_1', self.q_1)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Smallest modulus factor', 'q_min', self.q_min)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Modulus', 'q', self.q)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Parameter for soundness amplification', 'l', self.l)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Dimension of witness', 'm_1', self.m_1)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Dimension of ABDLOP commitment randomness', 'm_2', self.m_2)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Infinity norm of commitment randomness', 'ξ', self.xi_s2)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Infinity norm of challenges', 'ρ', self.rho)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Manhattan-like norm of challenges', 'η', self.eta)
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Size of challenge space', '|C|', floor(log2(self.challenge_space_size)))        
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Compression parameter 1', 'gamma', self.gamma)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('Compression parameter 2', 'D', self.D)        
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate 1', 'M_1', self.M_1)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate 2', 'M_2', self.M_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling repetition rate 3', 'M_3', self.M_3)
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Rejection sampling loss 1', 'ε_1', 0 if self.eps_1 == 0 else int(log2(self.eps_1)))
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Rejection sampling loss 2', 'ε_2', 0 if self.eps_2 == 0 else int(log2(self.eps_2)))
        tmp += '| {:60s} | {:^10s} | 2^{:<18d} |\n'.format('Rejection sampling loss 3', 'ε_3', 0 if self.eps_3 == 0 else int(log2(self.eps_3)))
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack 1 (security proof)', 'α_1', self.alpha_1)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack 2 (security proof)', 'α_2', self.alpha_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Rejection sampling slack 3 (security proof)', 'α_3', self.alpha_3)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian width for y_1', 'σ_1', self.s_1)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian width for y_2', 'σ_2', self.s_2)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Gaussian width for y_3', 'σ_3', self.s_3)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Euclidean norm bound on the witness', 'B', self.bound_witness)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Norm bound from approximate range proof', 'B_arp', self.B_arp)
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 1: B_i^2', 'Cond. 1', floor(self.cond_1_bound))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 2: 41*n*m_1*B_arp', 'Cond. 2', floor(self.cond_2_bound))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 3: B_arp^2 - B_i^2', 'Cond. 3', floor(self.cond_3_bound))
        tmp += '| {:60s} | {:^10s} | {:<20d} |\n'.format('ARP bound condition 4: for binary tag', 'Cond. 4', floor(self.cond_4_bound))
        tmp += '| {:60s} | {:^10s} | 2^{:<18.5f} |\n'.format('(Pre) Soundness error', 'δ_s', log2(self.pre_soundness_error))
        tmp += '\n[+] Proof Estimated Performance (KB)\n'
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Common Random String (KB)', '|crs|', self.crs_size / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Incompressible elements (KB)', '|π_1|', self.incompressible_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Compressible elements (KB)', '|π_2|', self.compressible_bitsize / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Challenge (KB)', '|π_3|', self.size_c / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Total proof bitsize (KB)', '|π|', self.proof_bitsize / 2 ** 13.)
        tmp += 100 * '=' + '\n'
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of z1 (KB)', '|z_1|', self.size_z1 / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of z2 (KB)', '|z_2|', self.size_z2 / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of z3 (KB)', '|z_3|', self.size_z3 / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of c (KB)', '|c|', self.size_c / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of tA (KB)', '|tA|', self.size_tA / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of compression hints (KB)', '|hints|', self.size_hints / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of tB (KB)', '|tB|', self.size_tB / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of h (KB)', '|h|', self.size_h / 2 ** 13.)
        tmp += '| {:60s} | {:^10s} | {:<20.5f} |\n'.format('Size of t1 (KB)', '|t1|', self.size_t1 / 2 ** 13.)

        return tmp

def estimate_epid(join, sign, prove1, prove2):
    """
    Estimate concrete security and efficiency of the EPID based on chosen parameters
    - input:
        (Join_Parameters)       join_pms        -- Join parameters
        (Sign_Parameters)       sign_pms        -- Sign parameters
        (Issue_ZKP_Parameters)  prove1_pms   -- Issuance zero-knowledge proof parameters
        (Show_ZKP_Parameters)   prove2_pms    -- Show zero-knowledge proof parameters
    """
    # Print all parameters
    print(join)
    print(sign)
    print(prove1)
    print(prove2)

    # Compute issuance transcript sizes
    cmt_sz = join.n*join.d*ceil(log2(join.q))
    issproof_sz = prove1.proof_bitsize
    sig_sz = join.sig_bitsize
    iss_sz = cmt_sz + issproof_sz + sig_sz

    # Compute EPID signature size
    showproof_sz = prove2.proof_bitsize
    epid_sz = showproof_sz + sign.unif_bitsize + sign.seed_bitsize + sign.all_falcon_tokens

    # Compute platform signing key size
    sk_sz = join.sig_bitsize + join.v_11_bitsize + join.s_bitsize

    tmp = '\n[JOIN TRANSCRIPT SIZE]\n'
    tmp += '\n'
    tmp += '    |cmt|     =  %.3f KB        (user)\n' % (cmt_sz/2**13.)
    tmp += '  + |proof_1| =  %.3f KB       (user)\n' % (issproof_sz/2**13.)
    tmp += '  + |sig|     =  %.3f KB        (signer)\n' % (sig_sz/2**13.)
    tmp += '  _____________________\n'
    tmp += '  =  %.3f KB\n' % (iss_sz/2**13.)
    tmp += '\n'
    tmp += '\n[SECRET KEY SIZE]\n'
    tmp += '\n'
    tmp += '  =  %.3f KB\n' % (sk_sz/2**13.)
    tmp += '\n'
    tmp += '\n[EPID SIGNATURE SIZE]\n'
    tmp += '\n'
    tmp += '    |seed|     =  %.3f B\n' % (sign.seed_bitsize/2**3.)
    tmp += '  + |tag|      =  %.3f KB\n' % (sign.tag_bitsize/2**13.)
    tmp += '  + |h|        =  %.3f KB\n' % (sign.falcon_key_bitsize/2**13.)
    tmp += '  + |t|        =  %.3f KB\n' % (sign.token_bitsize/2**13.)
    tmp += '  + |c|        =  %.3f KB\n' % (sign.c_bitsize/2**13.)
    tmp += '  + N|x_{i,2}| =  %.3f KB\n' % (sign.all_falcon_tokens/2**13.)
    tmp += '  + |proof_2|  =  %.3f KB\n' % (showproof_sz/2**13.)
    tmp += '  _____________________\n'
    tmp += '  =  %.3f KB\n' % (epid_sz/2**13.)
    print(tmp)

    # Compute security of all assumptions
    print("\n[+] START LOG [+]")
    ## Join assumptions
    msis_beta_I = sqrt(floor( (sqrt(join.B_11_prime_s + join.B_12_prime_s) + sqrt(join.d * join.n) * join.B_2) ** 2 + join.B_3_s + join.n*join.m + 1 ))
    msis_I_res = estimate_SIS(n=join.n * join.d, m=join.n * (2 * join.d + join.k - join.l + join.m + 1), q=join.q, beta=msis_beta_I, cost_model=COST_MODEL, estimator=True, rough=ROUGH)
           
    msis_beta_II = sqrt(floor( (2 * sqrt(join.B_11_prime_s + join.B_12_prime_s) + sqrt(join.d * join.n) * sqrt(4*join.B_2_s + 2*join.n*join.m)) ** 2 + 4*join.B_3_s ))
    msis_II_res = estimate_SIS(n=join.n * join.d, m=join.n * (2 * join.d + join.k - join.l), q=join.q, beta=msis_beta_II, cost_model=COST_MODEL, estimator=True, rough=ROUGH)

    mlwe_res = estimate_LWE(n=join.n * join.d, q=join.q, Xs=ND.CenteredBinomial(1), Xe=ND.CenteredBinomial(1), m=join.n * join.d, cost_model=COST_MODEL, rough=ROUGH)

    ## Sign Assumptions
    rsis_beta = 2 * sqrt((1 + 4*sign.eta**2) * sign.n)
    rsis_res = estimate_SIS(n=sign.n, m=sign.n * (Q_H1 + 1), q=sign.p, beta=rsis_beta, cost_model=COST_MODEL, estimator=True, rough=ROUGH)

    rlwe_res = estimate_LWE(n=sign.n, q=sign.p, Xs=ND.Uniform(-1,1), Xe=ND.Uniform(-sign.eta,sign.eta), m=sign.m, cost_model=COST_MODEL, rough=ROUGH)

    ntru_res = estimate_NTRU(n=sign.n, q=sign.p, Xs=ND.DiscreteGaussian(sign.sigma_fg / sqrt(2*pi)), Xe=ND.DiscreteGaussian(sign.sigma_fg / sqrt(2*pi)), m=sign.m, ntru_type="circulant", cost_model=COST_MODEL, rough=ROUGH)

    ## Prove1 assumptions
    prove1_mlwe_res = estimate_LWE(n=prove1.n * (prove1.m_2 - (prove1.d + floor(256/prove1.n) + prove1.l + 1)), q=prove1.q, Xs=ND.CenteredBinomial(prove1.xi_s2), Xe=ND.CenteredBinomial(prove1.xi_s2), m=prove1.n * prove1.m_2, cost_model=COST_MODEL, rough=ROUGH)
    
    prove1_msis_beta = 4 * prove1.eta * sqrt(prove1.B_1_s + prove1.B_2_s)
    prove1_msis_res = estimate_SIS(n=prove1.n * prove1.d, m=prove1.n * (prove1.m_1 + prove1.m_2), q=prove1.q, beta=prove1_msis_beta, cost_model=COST_MODEL, estimator=True, rough=ROUGH)

    ## Prove2 assumptions
    prove2_mlwe_res = estimate_LWE(n=prove2.n * (prove2.m_2 - (prove2.d + floor(256/prove2.n) + prove2.l + 1)), q=prove2.q, Xs=ND.CenteredBinomial(prove2.xi_s2), Xe=ND.CenteredBinomial(prove2.xi_s2), m=prove2.n * prove2.m_2, cost_model=COST_MODEL, rough=ROUGH)
    
    prove2_msis_beta = 4 * prove2.eta * sqrt(prove2.B_1_s + prove2.B_2_s)
    prove2_msis_res = estimate_SIS(n=prove2.n * prove2.d, m=prove2.n * (prove2.m_1 + prove2.m_2), q=prove2.q, beta=prove2_msis_beta, cost_model=COST_MODEL, estimator=True, rough=ROUGH)
    print("[+] END LOG [+]\n")

    # Print hardness
    print_sis = lambda name,res,beta,smaller: print("\t[*] Hardness of %s \t>>\tBKZ-β = %d \t CSec = %.3f \t QSec = %.3f \t Bound β = %.2f \t[β < q: %s]" % (name,res[2],res[3],res[4],beta,smaller))
    print_assumption = lambda name,res: print("\t[*] Hardness of %s \t>>\tBKZ-β = %d \t CSec = %.3f \t QSec = %.3f" % (name,res[0],res[2],res[3]))

    print_sis("M-SIS (I)", msis_I_res, msis_beta_I, msis_beta_I<join.q)
    print_sis("M-SIS (II)", msis_II_res, msis_beta_II, msis_beta_II<join.q)
    print_assumption("M-LWE    ", mlwe_res)
    print_sis("R-SIS    ", rsis_res, rsis_beta, rsis_beta<sign.p)
    print_assumption("R-LWE    ", rlwe_res)
    print_assumption("NTRU    ", ntru_res)
    print_sis("M-SIS (π1)", prove1_msis_res, prove1_msis_beta, prove1_msis_beta<prove1.q)
    print_assumption("M-LWE (π1)", prove1_mlwe_res)
    print_sis("M-SIS (π2)", prove2_msis_res, prove2_msis_beta, prove2_msis_beta<prove2.q)
    print_assumption("M-LWE (π2)", prove2_mlwe_res)

    # Computing hardness bounds
    hardness_bound = lambda res: 2**(-res[-1] if QUANTUM else -res[-2])
    e_msis_I = hardness_bound(msis_I_res)
    e_msis_II = hardness_bound(msis_II_res)
    e_mlwe = hardness_bound(mlwe_res)
    e_rsis = hardness_bound(rsis_res)
    e_rlwe = hardness_bound(rlwe_res)
    e_ntru = hardness_bound(ntru_res)
    e_mlwe_prove1 = hardness_bound(prove1_mlwe_res)
    e_msis_prove1 = hardness_bound(prove1_msis_res)
    e_mlwe_prove2 = hardness_bound(prove2_mlwe_res)
    e_msis_prove2 = hardness_bound(prove2_msis_res)

    e_snd_1 = prove1.pre_soundness_error + e_msis_prove1
    e_snd_2 = prove2.pre_soundness_error + e_msis_prove2

    e_zk_issue = prove1.eps_1/prove1.M_1 + prove1.eps_2/prove1.M_2 + prove1.eps_3/prove1.M_3 + e_mlwe_prove1
    e_zk_show = prove2.eps_1/prove2.M_1 + prove2.eps_2/prove2.M_2 + prove2.eps_3/prove2.M_3 + e_mlwe_prove2

    # Non Frameability 
    e_hybrid = e_zk_issue + sign.Q_sign * e_zk_show + e_mlwe + Q_H3*2*sign.p**(-sign.n / 2) 
    e_hybrid += (Q_H3 + sign.Q_sign)*e_ntru + sign.N * sign.Q_sign * (sign.eps/(1+sign.eps) + ((1 + sign.eps/(2*sign.n))/(1 - sign.eps/(2*sign.n)))**(2*sign.n) - 1)
    e_hybrid += Q_H2 * 3**(-sign.n)
    e_non_frameability = 2*max(e_hybrid + e_snd_2 + e_rlwe, e_snd_2 + e_rsis) # guessing factor Q_join ignored here
    security_non_frameability = -log2(e_non_frameability)

    # Anonymity 
    e_anonymity = e_hybrid + e_rlwe # guessing factor Q_join ignored here
    security_anonymity = -log2(e_anonymity)

    # Unforgeability
    tag_space_size = comb(join.n, join.w)
    e_kl = (join.k - join.l) * e_mlwe 
    e_m = join.m * e_mlwe

    ## Trapdoor switching loss
    a = 1 - 1/(2 * join.sec)
    o = 2 * join.sec
    eps = 2 ** LOG2_EPS
    delta = ((1+eps)/(1-eps))**(2*(join.n-1)*join.d*(join.l + 1) + 4*join.d + 4) * ((1+eps/(join.n*join.d*join.k))/(1-eps/(join.n*join.d*join.k)))**(2*join.n*join.d*join.k)
    loss_TS = (1 + o*(o-1)/(2*(2-delta)**(o+1)) * (delta-1)**2)**(join.Q_join/o)
    h = lambda Adv: e_kl + loss_TS * (2*e_kl + loss_TS * (e_kl + Adv)**a)**a 
    C = 2
    p_tail = 2 ** (-(join.sec + 3))

    ## Computing loss through hybrid argument
    eps_I = C * (tag_space_size - join.Q_join) * e_msis_I 
    eps_II = C * join.Q_join * e_msis_II / (1 - p_tail)**4
    for _ in range(join.d):
        eps_I = h(eps_I)
        eps_II = h(eps_II)
    eps_II = C**2*e_m + (1+eps)/(1-eps)*(e_snd_1 + 4*join.M_11*join.M_12*eps_II)
    lambda_4 = e_snd_2 + 2 * max(eps_I, eps_II)

    e_unforgeability = 3 * max(e_snd_2, e_non_frameability, lambda_4) # guessing factor N_SRL ignored here
    security_unforgeability = -log2(e_unforgeability)

    tmp = '\n'
    tmp += '[CORRECTNESS ERROR] Achieved: 2^%.3f\n' % (sign.log_correctness_error)
    tmp += '[NON-FRAMEABILITY CONCRETE SECURITY] Achieved: %.3f\n' % (security_non_frameability)
    tmp += '[ANONYMITY CONCRETE SECURITY] Achieved: %.3f\n' % (security_anonymity)
    tmp += '[UNFORGEABILITY CONCRETE SECURITY] Achieved: %.3f\n' % (security_unforgeability)

    print(tmp)

ZK_OPTIMIZATIONS = True
join_pms = Join_Parameters(target_bitsec=128, n1=2048, n2=256, d=4, l=2, q_start=ceil(2**18.95))
sign_pms = Sign_Parameters(target_bitsec=128, n1=2048, N=1000)
prove1_pms = Issue_ZKP_Parameters(target_bitsec=128, n=64, d=20, m_2=58, q_1_start=ceil(2 ** 19), gamma=2**19, D=11, join=join_pms, bimodal=ZK_OPTIMIZATIONS, compression=ZK_OPTIMIZATIONS, garbage=ZK_OPTIMIZATIONS)
prove2_pms = Show_ZKP_Parameters(target_bitsec=128, n=64, d=23, m_2=80, q_1_start=ceil(2 ** 35.7), gamma=2**29, D=21, join=join_pms, sign=sign_pms, prove1=prove1_pms, bimodal=ZK_OPTIMIZATIONS, compression=ZK_OPTIMIZATIONS, garbage=ZK_OPTIMIZATIONS)
# update join and prove1 parameters with new modulus q_join
join_pms = prove2_pms.join_pms
prove1_pms = prove2_pms.prove1_pms

estimate_epid(join_pms, sign_pms, prove1_pms, prove2_pms)
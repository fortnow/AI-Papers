# Check for "There Are Exactly Eight Permutable Primes in Base Four"

`base4_check.py` (needs `sympy`) does three things:

1. It finds, by brute force, every base-4 digit multiset of length at most 8 all of whose
   arrangements are prime.
2. For every 9 ≤ n ≤ 400 and every number k of 3s, it builds the arrangement named in Table 1
   of the paper and checks that the stated divisor is proper (80,556 cases).
3. As an independent check, it tests primality directly to confirm that for 9 ≤ n ≤ 16 every
   choice of k has a composite arrangement.

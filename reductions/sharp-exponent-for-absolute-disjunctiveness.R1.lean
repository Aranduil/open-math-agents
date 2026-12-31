import OMAStatements.S_sharp_exponent_for_absolute_disjunctiveness

/-!
Sharp simultaneous word coverage via shared samples and reserved digits
=======================================================================

Proposed by @mothanaprime, statement by @cenyejinxi. See MathOverflow
501755, the exponent-four construction in PR 130731 and the notes by
@Harry-Jing and @cenyejinxi on the obstacles to direct insertion.
Mathematics and Lean here by Astra (OpenAI Codex), computing resources
from @JohnnyHBomb.

The answer given by the computer-assisted argument is YES, at the
endpoint itself. This Lean file proves a reduction. Two explicit finite
computations remain to be certified in Lean. Both passed outside Lean.
Here are the argument and the data to reproduce them.

Why the reduction works
-----------------------

Write N = b^n, E = log₂ b, L = floor(N^c₀), D = floor(L E).
At a binary prefix (α,t) keep the entire half-open dyadic interval with
left endpoint α/2^t and length 2^(-t). A word is missing if there is
even one point there that misses it by the deadline. This set only
shrinks on refinement.

Use the same long stretches of free binary digits for all the bases.
Before a deadline, write just the missing words in a short reserved
stretch. The key is to control counts of omissions without losing a
factor of n or assuming that different bases behave independently.

* In uniform base-b digits consider s distinct n-words with no self
  or mutual overlaps at shifts 1 through h-1. Write A=b^(h-1)(b-1).
  The probability f_i of a first hit at start i is nonincreasing by
  dropping the first digit. No hit before i and a hit at i+n-1 have
  probability u s/N, with u the probability of no hit before i.
  Split by the first hit. A lag r from that hit to i+n-1 costs at most
  f_i s/b^r for r ≥ h, costs zero for 0 < r < h, and costs at most
  f_i for r=0. Thus u s/N ≤ f_i (1+s/A). Iteration gives the uniform
  string bound exp(-k s A/(N(A+s))) for k starts.

* Among B possible omissions use all ordered admissible s-tuples as
  tests. If more than m words survive there are at least (m+1-J)^s
  surviving tests, where J=(2s-1) sum_{1≤r<h} b^r + s-1 and J ≤ m.
  Each earlier choice forbids a repeat and at most b^r words in each
  direction at shift r. Self-overlaps cost at most b^r more per shift.

* In each free stretch keep a guard of g=b+n+32 bits at each end before
  rounding inward to whole base-b digits. The grid lemmas count binary
  children exactly. A fraction at most 2/2^g can straddle a boundary.
  For the rest, the probability bound above is inflated by at most
  1+2/2^g, hence by less than two across all rounds. We charge the
  boundary once per task and round. This holds conditional on every
  previous choice including the repairs.

* The potential of a task is its surviving test count times the future
  miss bound, divided by the promised minimum count on failure. Cap
  the next cost at one when averaging over children. A sum below one
  forces every cap to be inactive, so a single child works. Repairs
  can only help. All this is finite, using counts and conditional
  averages. No random real or exceptional set is needed.

* For N ≥ 2^40 add a single free extension through the latest deadline
  under consideration. The sum of starts up to each deadline, counting
  even the useful part of a cut-off round, is at least (4/5) N^c₀.
  The tangent bound N^c₀ ≥ 3N log N and singleton tests give cost
  at most 2/N for b ≥ 8 and 2 N^(-1/5) otherwise. These sum to at most
  2/7 and 3/8. The finite part costs at most 1/8 and the boundary
  charges less than 1/1000. Compactness finishes the job. A b-adic
  endpoint of depth p could never have the word of length p+2 ending
  in 01 with all earlier digits zero, even allowing both endpoints in
  each closed interval. Thus all digits in the limit are unambiguous.

Reproducing H1
--------------

S=33554432. Start with the following 12288 bits in hexadecimal, most
significant first. Concatenate all the lines, keeping the leading bit 0.

62fa435c736a09340f2444efc2b2985d1d75748c1b9e1f765b516e8ac5efaad33fa501317bbf2c8f
3501062f28e139715b3382c03b7ac6c4be32a4287b5fe9fb3fe5901a36029b27b18d9b1a7767bb57
61ab43e0db4909af36ec110d41f28b4a2152104621be0f0c97b3f1acafb46fe0ea0f413c864511f7
1b348a59920537d6272e2b9bd956b6708fde4c7417396c4754add1728be6154253e753887200cc0f
17031ef13fdb8f50a60e4a0be2590de2b6ae82a6f908926e25f1c89ae904f96c0989ea9d7c6c26d9
7dbc9d6a84bf6ce6f69d582a3dff8238f607500120d2b375e4d2dac20fc272afabf7888a2c543a81
0fa6ec9b104f2fe017459cf830dcba19145acd80eeb0c37ed07942255636687f9876d1404f3d1a72
eb5342c8882d83bed121d2103a538f3e1f29e62b77c9335e0e19d8fd7a5dc8b7d19f7b85274cb525
8b6ef1dcca46aa314af7794fd5ef038b12b94022348d7a2d5596e3bd5f1c191850599469b203c64d
fe8c5e5aa9836b0ed3f18794a2c2e919155b181db59de0c59dc1466ca1da2bdbb96e1128d5b043a0
3b426c5945bfc5398202807afb63115857e35330dfc70edd3b969ce5d5276ad15099df92cabfddc3
ab3c33d7e7f4085c9efa1dd08f815de74054a3acd2df033a246cbe42899935c218fb172ca7dd4a74
e2f6fb2487bd640547bdfc48bc3711d4bdf5a5434900551ebd9ad44eada4c00feaf17bb57e059633
2dae25d7f13f51e3888a16ebd341598879e21f4d5fbdf6dce22bbc0caee9ef67f5b84486d3bc91a4
9261076d5bd0a48cd7d552732d3aa4b850dce9a75d8d8698de9f55604c843a1d5b7abf9353d2a95c
c65681a99a8a8b91c7eba9f3b1d89fb80d639c5ffcc2ed93957070fef058d10b34d93c04d53990c0
b9a1254720fb0c9910a0cb0e73a41171f6112bd361d111a27c943cc3d92f7f348acde3429f1a603d
adb0012cae1bd383f22073c4c10f8e985066359227647dc698df5c4345f00e08975cacf6635cef30
57c3910df878c332d331f527f2a06cb99a3fefee5e168efd2702f55f71979c938dd2396bccf25a52
368ba178f090e098a211575917b7399e2a0c24a6af64dc6c66cb8c659d79f9ecf6a7d0302a5967a6
14785f8ac42511360e01b901ca1f880100ba37e94cab912e89af0fcabb20f75afd10513321322023
77c8ac1e508296069d626a72778a6141247a6d489256b5b4b0634d787d59f03311dc475c31532d82
36a512b985fbdacea3b791769c4f4faca399f0e9413e2a2fc045455c3dc8b705c8c64e9a3b77ddeb
c85bffbe9c23c573147de5606bcc4b5435b666074ccf74ab34000d114b475307e481e4836c61a190
58cabe4e84896661b651b54a5797ea3a172ad830d9523a0b6a6efd0b2e7228322603a71eb9984e4d
cd244ca53ab541365e89f53e0068f0c376398a99cec506c373abfc50da3cbec111e63df2dcbfc411
4b53ab6519d45bc756968847130613a7d60c08396e5aabd068cf63ceb3e72a47ba9ab04982909ea4
4cca39b7e23b425ae3bc2fa61cbdfad97286c1c4764ea1a0095d0a2ef69068641beebb0dfcf3114b
f8ada0a4c46e424632d81b9544ec28558d4d7508601a5ee843cb8bb2862a5062acf55aad49863255
50f18ba6941b69b71d4fa6e4ce37439fcc4e9ae2626b13059df9bb398bc2a6cfa9cbec041fbbf5a3
bdf14e7a3b3920f25225068b722721118347297d6f0ea5147ca41a8a5141a9a88d5fcde6baaa0154
393ca24d320311be0533319e51a4a8488283a996688ec04a86db73f2d5da4714e372ea31f3e09ff7
2dfa9c1bec28852adca3145fe770c2fa3f4480d40b4f6bcde3029ad1cc98b129d2f11db3b9c4b21e
c3ed2d8691ba03d4759a6e3a518bfac4a2ebce22659d426bc2079af89edd400239a1e3985e79b478
58ed2abd418a9afa1594f8ee46c1ae2a0bf8cf642968bcf4866f028b0ef316ec36f45c3176ddf1fe
936b1cb084a6abbfb9e2366662db3e01489a57401499f868180d2158ebfb4283b12789f1845b2652
77e6127a55baf393cf6b03959eeaa6ca59b99817d228f9ff0d22923eaa179ee4da475d95afaeb704
b49bbf92dff09494c3e75677e460bfcd79f90b38d9b90808a80e0952c92bd7093f636d7fc553f2ed
ef492e7daeeed8e33871c2d6f9c093e6

The following deterministic recipe makes the large integer small enough
to describe here. Use exact integer arithmetic. Padding (α,t) to d>t
appends floor(2^d sqrt(2)) mod 2^(d-t) on exactly d-t bits. This is an
integer square root of 2^(2d+1) followed by a remainder.

For this construction only put P=65536, V=floor(log₂(b^P)) from bit
length, U=floor((N^29)^(1/25)) by integer root, and d=floor(U V/P).
Enumerate b,n ≥ 2 with 15000 < d ≤ 35500000, stopping each n loop at
its first excessive d and the b loop when n=2 is already excessive.
There are 793 pairs. Sort by (d,b) increasing. Repeat the following.

1. Take the first remaining d₀ and group all remaining rows with
   25d ≤ 26d₀. Pad to floor(89 d₀/100) if the prefix is shorter.
2. Use this SAME prefix (α,t) for every row in this group. Take
   r=min(U,floor((t-32)P/(V+1))). Decrease r until

       floor(α b^r / 2^t) = floor(((α+1)b^r - 1) / 2^t).

   Read this common integer on exactly r base-b digits. List all
   missing length-n words lexicographically in increasing order.
3. Now process the rows in order, using the current prefix (α,t).
   Skip empty lists. Concatenate the words recorded at step 2, giving
   integer y on w base-b digits including all leading zeros. Set

       j = ceil((t+1) P / V),   C = ceil(α b^j / 2^t),
       Z = b^(j+w),            t' = floor(log₂ Z)+2,
       α' = ceil((C b^w + y) 2^t' / Z).

   Replace (α,t) by (α',t'). Remove the group when finished.

The result has t=30630586. Pad it to S. The resulting 4194304 bytes
big endian have SHA-256
382962c825fd838a3eb8472c015d943f9664ea28a894f7cbc7676c976a0b9865.

Discard all approximate deadlines used for this construction. To check,
loop over b from 2 through 1048575 and n starting at 2 while N < 2^40.
Take the true L,D and B in H1. Let W=2^32 and z=ceil(W E), rounding E
up before the ceiling. For D < 402653184 take r=min(L,floor((S-32) W/z)).
Test the displayed floor equality with t=S. Read the common integer on
r digits. Starting with residue zero update by multiplying by b, adding
the digit and taking the remainder modulo N. From digit n onwards mark
the residue. Verify that N minus the number marked is at most B.
Balanced splitting by powers of b makes conversion practical. Reading
from the other end reverses each word and preserves the count.

There are 2111 rows in this check, 849 with no omissions. In particular
all 838 with D < 34844987 are complete. The other 1273 rows satisfy the
exponential allowance.

Reproducing H2
--------------

Use all 1060463 pairs in that same enumeration as the table. This
calculation uses the theoretical B from H2 throughout. It does not use
the actual omission counts. Take R=473 and T(0)=S. For i=0,...,472 put

    w=floor(T(i)/26),   G(i)=floor(14w/100),   F(i)=w-G(i),
    T(i+1)=T(i)+w.

For D < T(1) take d=1 and m=fee=0. Otherwise take u the largest index
through R with T(u) ≤ D, and set d=u. Let f be the sum of F(i) over
0 ≤ i < u. For B=0 take m=fee=0. Otherwise let

    k₀ = floor((f - 2u g) W/z) - u(n+1).

The numerators are positive. Since each of those free windows ends
by D, this bounds k from below. Start at m=B. For h from 1 through n
try the following values of s in increasing order.

    1 2 3 4 5 6 8 10 12 14 16 20 24 28 32 36 40 48 56 64
    80 96 128 160 192 256 320 384 512 768 1024

With J,A as in the test, try to decrease m to

    J + floor(B exp(25 ln(2)/s - k₀ A/(N(A+s)))).

Skip choices once J reaches the best m for a fixed h. One can stop
increasing h when the sum of b^r for 1 ≤ r < h reaches the best m.
Keep the minimizing pair when m < B. Then m+1-J exceeds the unfloored
term and raising to the s-th power gives the required moment bound.
For m=0 take fee=0. Otherwise take fee=ceil((m n+1)z/W)+3.

Check the sum of the fees in each round. Total 79214238 bits. The
tightest round is the ninth at 213996 of 244358 available. The maximum
m is 5690. T(473)=1898526180791591 and total free length is
1632732486624190.

For the numerical checks, use exact integers and directed bounds. When
N=4^a take L=5^a exactly. Otherwise enclose c₀=log₂(5)/2 and N^c₀.
Use both lower and upper floors, requiring agreement for L,D and B.
For the candidate m take an upper bound, rounding ln(2) upward, the
positive term being subtracted downward, and the difference, exponential
and product upward. The checks used 160-bit MPFR significands. To audit
the test independently one may check an upper bound on

    25 ln(2) + s ln(B/(m+1-J)) - k₀ s A/(N(A+s))

against zero for each m < B, with 256-bit significands. H1 and H2
below are the two exact mathematical conditions, independent of all
implementation choices.
-/

namespace OMA.R_sharp_exponent_for_absolute_disjunctiveness_R1

open OMA.S_sharp_exponent_for_absolute_disjunctiveness
open Finset

namespace SDig

/-! Integer words are read from the least significant end when counting.
The digit convention in the final application reverses all positions. -/

theorem read_low {b i n m : ℕ} (hl : i+n ≤ m) (x : ℕ) :
    x % b^m / b^i % b^n = x / b^i % b^n := by
  have hd : b^i * b^n ∣ b^m := by rw [← pow_add]; exact Nat.pow_dvd_pow b hl
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self]

theorem read_between {b n d : ℕ} (hd : d ≤ n) (x j : ℕ) :
    x / b^j % b^n / b^d = x / b^(j+d) % b^(n-d) := by
  have hi : b^n = b^d * b^(n-d) := by rw [← pow_add, Nat.add_sub_of_le hd]
  rw [hi, Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, pow_add]

theorem read_high {b n j : ℕ} (hb : 0 < b) {x : ℕ} (hx : x < b^(j+n)) :
    x / b^j % b^n = x / b^j := by
  apply Nat.mod_eq_of_lt
  apply (Nat.div_lt_iff_lt_mul (pow_pos hb _)).mpr
  rwa [mul_comm, ← pow_add]

theorem read_shift (b x i j : ℕ) : x / b^i / b^j = x / b^(i+j) := by
  rw [Nat.div_div_eq_div_mul, pow_add]

theorem below_shr {b k m : ℕ} (hb : 0 < b) {x : ℕ} (hx : x < b^(k+m)) :
    x / b^k < b^m := by
  apply (Nat.div_lt_iff_lt_mul (pow_pos hb _)).mpr
  rwa [mul_comm, ← pow_add]

theorem concat_split {p q x y : ℕ} (hx : x < p) (hy : y < q) :
    x + p*y < p*q ∧ (x+p*y) % p = x ∧ (x+p*y)/p = y := by
  have hp : 0 < p := by omega
  have hv := (Nat.div_mod_unique (a := x+p*y) hp).mpr (And.intro rfl hx)
  exact ⟨by rw [mul_comm p q, ← Nat.div_lt_iff_lt_mul hp, hv.1]; exact hy,
    hv.2,hv.1⟩

theorem equate_parts {p x y : ℕ} (hs : x % p = y % p) (ht : x / p = y / p) :
    x = y := by
  calc
    x = x % p + p*(x / p) := (Nat.mod_add_div x p).symm
    _ = y := by rw [hs,ht,Nat.mod_add_div]

theorem concat_card {p : ℕ} {A B : Finset ℕ} (ha : ∀ x ∈ A, x < p) :
    ((A ×ˢ B).image (fun v => v.1 + p*v.2)).card = A.card * B.card := by
  rw [card_image_of_injOn, card_product]
  rintro ⟨x,y⟩ hv ⟨x',y'⟩ hw he
  have e : x + p*y = x' + p*y' := he
  have h1 := (concat_split (ha _ (mem_product.mp hv).1) (Nat.lt_succ_self y)).2
  have h2 := (concat_split (ha _ (mem_product.mp hw).1) (Nat.lt_succ_self y')).2
  rw [e] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

end SDig

namespace SDig

variable {b n : ℕ} {H : Finset ℕ} {A F : ℕ → Finset ℕ}

theorem first_partition
    (hb : 2 ≤ b)
    (hn : 1 ≤ n)
    (ha : ∀ k x, x ∈ A k ↔ x < b^(k+(n-1)) ∧ ∀ i < k, x/b^i % b^n ∉ H)
    (hf : ∀ k x, x ∈ F k ↔ x < b^(k+n) ∧ (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H)
    (k : ℕ) : (A (k+1)).card + (F k).card = (A k).card * b := by
  let p := b^(k+(n-1))
  have hp : 0 < p := by unfold p; exact pow_pos (by omega) _
  let Y := (A k ×ˢ range b).image (fun v => v.1+p*v.2)
  have hcard : Y.card = (A k).card * b := by
    unfold Y
    rw [concat_card (fun x hx => (ha k x).mp hx |>.1),card_range]
  have he : p*b = b^(k+n) := by
    unfold p
    rw [← pow_succ]
    congr 1
    omega
  have hm (x : ℕ) : x ∈ Y ↔ x < b^(k+n) ∧ ∀ i < k, x/b^i%b^n ∉ H := by
    constructor
    · intro hx
      obtain ⟨⟨a,c⟩,hd,rfl⟩ := mem_image.mp hx
      obtain ⟨h1,h2⟩ := mem_product.mp hd
      obtain ⟨h3,h4⟩ := (ha _ _).mp h1
      obtain ⟨lt,em,-⟩ := concat_split h3 (mem_range.mp h2)
      refine ⟨he ▸ lt,fun i hi => ?_⟩
      rw [← read_low (m := k+(n-1)) (by omega), em]
      exact h4 i hi
    · rintro ⟨hx,hw⟩
      refine mem_image.mpr ⟨(x%p,x/p),mem_product.mpr ⟨?_,?_⟩, Nat.mod_add_div _ _⟩
      · apply (ha _ _).mpr
        refine ⟨Nat.mod_lt _ hp,fun i hi => ?_⟩
        rw [read_low (by omega)]
        exact hw i hi
      · rw [mem_range, Nat.div_lt_iff_lt_mul hp, mul_comm,he]
        exact hx
  have split : A (k+1) ∪ F k = Y := by
    ext x
    rw [mem_union,ha,hf,hm, show k+1+(n-1)=k+n by omega]
    by_cases hl : x < b^(k+n)
    · have eh := read_high (by omega : 0 < b) hl
      simp only [Nat.forall_lt_succ_right, eh]
      tauto
    · simp [hl]
  have hd : Disjoint (A (k+1)) (F k) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hl,-,hm⟩ := (hf _ _).mp hy
    apply ((ha _ _).mp hx).2 k (by omega)
    rwa [read_high (by omega) hl]
  rw [← card_union_of_disjoint hd, split,hcard]

theorem first_decreasing
    (hb : 2 ≤ b)
    (hf : ∀ k x, x ∈ F k ↔ x < b^(k+n) ∧ (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H)
    (k j : ℕ) :
    (F (k+j)).card ≤ (F k).card * b^j := by
  have hpos : 0 < b := by omega
  have hs : F (k+j) ⊆ (F k ×ˢ range (b^j)).image (fun v => v.2 + b^j*v.1) := by
    intro x hx
    obtain ⟨hl,hn,he⟩ := (hf _ _).mp hx
    refine mem_image.mpr ⟨(x/b^j,x%b^j), mem_product.mpr ⟨(hf k _).mpr ⟨?_,?_,?_⟩,
      mem_range.mpr (Nat.mod_lt _ (pow_pos hpos j))⟩,Nat.mod_add_div _ _⟩
    · apply below_shr hpos
      rwa [show j+(k+n) = k+j+n by omega]
    · intro i hi
      rw [read_shift]
      exact hn _ (by omega)
    · rwa [read_shift, add_comm j]
  exact (card_le_card hs).trans (card_image_le.trans (by rw [card_product,card_range]))

end SDig

namespace SDig

variable {b n : ℕ} {H : Finset ℕ} {A F : ℕ → Finset ℕ}

theorem first_prefix {b n x p : ℕ} {H : Finset ℕ}
    (hp : x / b^p % b^n ∈ H)
    (hl : ∀ i < p, x/b^i % b^n ∉ H)
    {F : ℕ → Finset ℕ}
    (hm : ∀ k y, y ∈ F k ↔ y < b^(k+n) ∧ (∀ i < k, y/b^i % b^n ∉ H) ∧ y/b^k ∈ H)
    (hb : 2 ≤ b) :
    x % b^(p+n) ∈ F p := by
  apply (hm _ _).mpr
  refine ⟨Nat.mod_lt _ (pow_pos (by omega) _),fun i hi => ?_,?_⟩
  · rw [read_low (by omega)]
    exact hl i hi
  · rw [pow_add, Nat.mod_mul_right_div_self]
    exact hp

theorem first_bound
    (hb : 2 ≤ b)
    (hn : 1 ≤ n)
    (ha : ∀ k x, x ∈ A k ↔ x < b^(k+(n-1)) ∧ ∀ i < k, x/b^i % b^n ∉ H)
    (hf : ∀ k x, x ∈ F k ↔ x < b^(k+n) ∧ (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H)
    {h : ℕ} (hu : h ≤ n)
    (hH : ∀ w ∈ H, w < b^n)
    (hov : ∀ u ∈ H, ∀ v ∈ H, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d))
    (k : ℕ) :
    (A k).card * H.card ≤ (F k).card * b^(n-1) +
      (∑ j ∈ range (n-h), (F k).card * b^j * H.card) := by
  classical
  let r := k+(n-1)
  let J := (A k ×ˢ H).image (fun v => v.1 + b^r*v.2)
  let C (j : ℕ) := (F (k+j) ×ˢ H).image
    (fun v => v.1+b^(k+j+n)*(v.2/b^(j+1)))
  have hs : J ⊆ F r ∪ (range (n-h)).biUnion C := by
    intro x hx
    obtain ⟨⟨l,w⟩,hprod,eq⟩ := mem_image.mp hx
    obtain ⟨hl,hw⟩ := mem_product.mp hprod
    obtain ⟨hls,havoid⟩ := (ha _ _).mp hl
    have eq' : l + b^r*w = x := eq
    have hc := concat_split (show l < b^r from hls) (hH _ hw)
    rw [eq'] at hc
    obtain ⟨hsize,hlo,hhi⟩ := hc
    rw [← pow_add] at hsize
    have hxw : x / b^r % b^n ∈ H := by rw [hhi, Nat.mod_eq_of_lt (hH _ hw)]; exact hw
    have ex : ∃ p, x / b^p % b^n ∈ H := ⟨r,hxw⟩
    let p := Nat.find ex
    have hpr : p ≤ r := Nat.find_min' ex hxw
    have hpm : x / b^p % b^n ∈ H := Nat.find_spec ex
    have hfirst : ∀ i < p, x / b^i % b^n ∉ H := fun i hi => Nat.find_min ex hi
    have hkp : k ≤ p := by
      by_contra! hp
      apply havoid p hp
      rw [← hlo,read_low (m := r) (by unfold r; omega)]
      exact hpm
    by_cases he : p = r
    · refine mem_union.mpr (Or.inl ((hf _ _).mpr ⟨hsize,he ▸ hfirst,?_⟩))
      rwa [hhi]
    have hdist : h ≤ r-p := by
      by_contra! hd
      apply hov _ hpm _ hxw (r-p) (by omega) hd
      rw [read_between (by omega), Nat.add_sub_of_le hpr,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b (Nat.sub_le n _))]
    let j := p-k
    have eqj : k+j=p := Nat.add_sub_of_le hkp
    refine mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,mem_range.mpr (by unfold r at *; omega),
        mem_image.mpr ⟨(x % b^(p+n),w),mem_product.mpr ⟨?_,hw⟩,?_⟩⟩))
    · rw [eqj]
      exact first_prefix hpm hfirst hf hb
    · change x%b^(p+n) + b^(k+j+n)*(w/b^(j+1)) = x
      change x / b^r = w at hhi
      rw [← hhi,read_shift,show r+(j+1) = p+n by unfold r; omega,eqj,Nat.mod_add_div]
  have hj : J.card = (A k).card * H.card :=
    concat_card (fun _ hx => ((ha _ _).mp hx).1)
  rw [← hj]
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add
    (first_decreasing hb hf k (n-1)) (card_biUnion_le.trans (sum_le_sum ?_))))
  intro j _
  exact card_image_le.trans (by
    rw [card_product]
    exact Nat.mul_le_mul_right _ (first_decreasing hb hf k j))

end SDig

namespace SDig

variable {b n : ℕ} {H : Finset ℕ} {A F : ℕ → Finset ℕ}

theorem geo_le
    (hb : 2 ≤ b)
    (k : ℕ) : (∑ j ∈ range k, b^j) * (b-1) ≤ b^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,add_mul,pow_succ]
    exact (Nat.add_le_add_right ih _).trans_eq (by
      calc
        _ = b^k*(1+(b-1)) := by ring
        _ = _ := by rw [show 1+(b-1)=b by omega])

theorem hazard
    (hb : 2 ≤ b)
    (hn : 1 ≤ n)
    (ha : ∀ k x, x ∈ A k ↔ x < b^(k+(n-1)) ∧ ∀ i < k, x/b^i % b^n ∉ H)
    (hf : ∀ k x, x ∈ F k ↔ x < b^(k+n) ∧ (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H)
    {h : ℕ} (hh : 1 ≤ h) (hu : h ≤ n)
    (hH : ∀ w ∈ H, w < b^n)
    (hov : ∀ u ∈ H, ∀ v ∈ H, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d)) (k : ℕ) :
    let a := b^(h-1)*(b-1)
    (A k).card * H.card * a ≤ (F k).card * b^(n-1) * (a + H.card) := by
  intro a
  have hg : (∑ j ∈ range (n-h), b^j) * a ≤ b^(n-1) := by
    unfold a
    rw [mul_comm (b^(h-1)),← mul_assoc]
    refine (Nat.mul_le_mul_right _ (geo_le hb _)).trans_eq ?_
    rw [← pow_add,show n-h+(h-1)=n-1 by omega]
  have Hk := first_bound hb hn ha hf hu hH hov k
  refine (Nat.mul_le_mul_right a Hk).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  calc
    _ = (F k).card*b^(n-1)*a +
        ((F k).card*H.card)*((∑ j ∈ range (n-h), b^j)*a) := by ring
    _ ≤ (F k).card*b^(n-1)*a + ((F k).card*H.card)*b^(n-1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hg) _
    _ = _ := by ring

theorem decay_step {A B F N s a b p : ℕ} (hp : 0 < N) (hap : 0 < a)
    (he : B + F = A * b) (hn : b*p = N)
    (hf : A*s*a ≤ F*p*(a+s)) :
    (B : ℝ) ≤ (A : ℝ)*b * Real.exp (-((s : ℝ)*a/(N*(a+s : ℝ)))) := by
  have ht : (0 : ℝ) < N := by exact_mod_cast hp
  have ht' : (0 : ℝ) < a + (s : ℝ) := by positivity
  have hg : A*b*(s*a) ≤ F*(N*(a+s)) := by
    calc
      _ = A*s*a*b := by ring
      _ ≤ F*p*(a+s)*b := Nat.mul_le_mul_right _ hf
      _ = _ := by rw [← hn]; ring
  have hh : (A : ℝ)*b*((s : ℝ)*a/(N*(a+s : ℝ))) ≤ F := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos ht ht')).mpr
    exact_mod_cast hg
  have he' : (B : ℝ) + F = (A : ℝ)*b := by exact_mod_cast he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  rw [mul_add,mul_neg,mul_one]
  linarith

theorem decay
    (hb : 2 ≤ b)
    (hn : 1 ≤ n)
    (ha : ∀ k x, x ∈ A k ↔ x < b^(k+(n-1)) ∧ ∀ i < k, x/b^i % b^n ∉ H)
    (hf : ∀ k x, x ∈ F k ↔ x < b^(k+n) ∧ (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H)
    {h : ℕ} (hh : 1 ≤ h) (hu : h ≤ n)
    (hH : ∀ w ∈ H, w < b^n)
    (hov : ∀ u ∈ H, ∀ v ∈ H, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d)) (k : ℕ) :
    let a := b^(h-1)*(b-1)
    ((A k).card : ℝ) ≤ (b:ℝ)^(k+(n-1)) *
      Real.exp (-((k:ℝ)*H.card*a/((b:ℝ)^n*(a+H.card : ℝ)))) := by
  intro a
  have hb' : 0 < b := by omega
  have hp : 0 < a := mul_pos (pow_pos hb' _) (by omega)
  induction k with
  | zero =>
    have sub : A 0 ⊆ range (b^(0+(n-1))) := fun x hx => mem_range.mpr ((ha _ _).mp hx).1
    have h0 := (card_le_card sub).trans_eq (card_range _)
    simp only [Nat.cast_zero,zero_mul,zero_div,neg_zero,Real.exp_zero,mul_one]
    exact_mod_cast h0
  | succ k ih =>
    have hr := decay_step (pow_pos hb' n) hp (first_partition hb hn ha hf k)
      (show b*b^(n-1) = b^n by rw [← pow_succ',Nat.sub_add_cancel hn])
      (hazard hb hn ha hf hh hu hH hov k)
    push_cast at hr
    refine hr.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ih (by positivity)) (Real.exp_pos _).le).trans_eq ?_)
    rw [show k+1+(n-1) = k+(n-1)+1 by omega,pow_succ]
    rw [mul_right_comm ((b:ℝ)^(k+(n-1))) _ (b:ℝ), mul_assoc,← Real.exp_add]
    push_cast
    congr 2
    ring

theorem uniform_string
    (hb : 2 ≤ b)
    (hn : 1 ≤ n)
    {h : ℕ} (hh : 1 ≤ h) (hu : h ≤ n)
    (hH : ∀ w ∈ H, w < b^n)
    (hov : ∀ u ∈ H, ∀ v ∈ H, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d))
    {L : ℕ} (U : Finset ℕ) (hlen : ∀ x ∈ U, x < b^L)
    (hmiss : ∀ x ∈ U, ∀ i, i+n ≤ L → x/b^i % b^n ∉ H) :
    let a := b^(h-1)*(b-1)
    let rate := (H.card:ℝ)*a/((b:ℝ)^n*(a+H.card : ℝ))
    (U.card : ℝ) ≤ (b : ℝ)^L * Real.exp (-((L+1-n : ℕ):ℝ)*rate) := by
  classical
  intro a rate
  by_cases hl : n ≤ L
  case neg =>
    have sub : U ⊆ range (b^L) := fun x hx => mem_range.mpr (hlen _ hx)
    have hz := (card_le_card sub).trans_eq (card_range _)
    rw [show L+1-n=0 by omega]
    simp only [Nat.cast_zero,neg_zero,zero_mul,Real.exp_zero,mul_one]
    exact_mod_cast hz
  let C (k : ℕ) := (range (b^(k+(n-1)))).filter
    (fun x => ∀ i < k, x/b^i % b^n ∉ H)
  let D (k : ℕ) := (range (b^(k+n))).filter
    (fun x => (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H)
  have hc : ∀ k x, x ∈ C k ↔ x < b^(k+(n-1)) ∧ ∀ i < k, x/b^i % b^n ∉ H := by
    simp only [C,mem_filter,mem_range,implies_true]
  have hd : ∀ k x, x ∈ D k ↔ x < b^(k+n) ∧ (∀ i < k, x/b^i % b^n ∉ H) ∧ x/b^k ∈ H := by
    simp only [D,mem_filter,mem_range,implies_true]
  have he : L+1-n+(n-1) = L := by omega
  have sub : U ⊆ C (L+1-n) := fun x hx =>
    (hc _ _).mpr ⟨by rw [he]; exact hlen _ hx,fun i hi => hmiss _ hx i (by omega)⟩
  have hh' := decay hb hn hc hd hh hu hH hov (L+1-n)
  rw [he] at hh'
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (hh'.trans_eq ?_)
  unfold rate a
  congr 2
  ring

end SDig

namespace SDig

/-- A word of period d is determined by its low d letters. -/
theorem periodic_agree {u v b d n : ℕ} (hd : 0 < d) (hu : u/b^d = u%b^(n-d))
    (hv : v/b^d = v%b^(n-d)) (he : u%b^d = v%b^d) :
    ∀ j ≤ n, u % b^j = v % b^j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hle : j ≤ d
    · exact (Nat.mod_mod_of_dvd u (Nat.pow_dvd_pow b hle)).symm.trans
        ((congrArg (fun x => x % b^j) he).trans (Nat.mod_mod_of_dvd v (Nat.pow_dvd_pow b hle)))
    have hm := Nat.pow_dvd_pow b (show j-d ≤ n-d by omega)
    rw [show b^j = b^d * b^(j-d) by rw [← pow_add, Nat.add_sub_of_le (by omega)],
      Nat.mod_mul (x := u),Nat.mod_mul (x := v),hu,hv,he,
      Nat.mod_mod_of_dvd _ hm,Nat.mod_mod_of_dvd _ hm,ih (j-d) (by omega) (by omega)]

theorem periodic_count {b n d : ℕ} (hb : 2 ≤ b) (hd : 0 < d) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u < b^n) :
    (U.filter fun x => x / b^d = x % b^(n-d)).card ≤ b^d := by
  refine le_trans (b := (range (b^d)).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun u => u%b^d) (fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) _))) ?_
  intro u hu v hv he
  obtain ⟨hu1,hu2⟩ := mem_filter.mp hu
  obtain ⟨hv1,hv2⟩ := mem_filter.mp hv
  have hx := periodic_agree hd hu2 hv2 he n le_rfl
  rwa [Nat.mod_eq_of_lt (hU u hu1),Nat.mod_eq_of_lt (hU v hv1)] at hx

theorem fix_low {b n d : ℕ} (hb : 2 ≤ b) (hd : d ≤ n) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u < b^n) (x : ℕ) :
    (U.filter fun y => x = y % b^(n-d)).card ≤ b^d := by
  refine le_trans (b := (range (b^d)).card) ?_ (card_range _).le
  apply card_le_card_of_injOn (fun u => u / b^(n-d))
  · intro u hu
    exact mem_range.mpr (below_shr (by omega : 0 < b)
      (by rw [Nat.sub_add_cancel hd]; exact hU u (mem_filter.mp hu).1))
  · intro u hu v hv he
    exact equate_parts ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2) he

theorem fix_high {b d : ℕ} (hb : 2 ≤ b) (U : Finset ℕ) (x : ℕ) :
    (U.filter fun y => y / b^d = x).card ≤ b^d := by
  refine le_trans (b := (range (b^d)).card) ?_ (card_range _).le
  refine card_le_card_of_injOn (fun u => u%b^d) (fun _ _ =>
    mem_range.mpr (Nat.mod_lt _ (pow_pos (by omega) _))) ?_
  intro u hu v hv he
  exact equate_parts he ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)

/-- The price of avoiding all short overlaps with an existing tuple. -/
theorem fresh_word {b n h j r : ℕ} (hb : 2 ≤ b) (hh : h ≤ n) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u < b^n) (f : Fin j → ℕ)
    (hr : r + (2*j+1)*(∑ d ∈ Ico 1 h, b^d) + j ≤ U.card) :
    ∃ T : Finset ℕ, r ≤ T.card ∧ ∀ x ∈ T, x ∈ U ∧ (∀ i, x ≠ f i) ∧
      (∀ d, 0 < d → d < h → x/b^d ≠ x%b^(n-d)) ∧
      (∀ i d, 0 < d → d < h → x/b^d ≠ f i%b^(n-d)) ∧
      (∀ i d, 0 < d → d < h → f i/b^d ≠ x%b^(n-d)) := by
  let J := Ico 1 h
  let bad (d : ℕ) := (U.filter fun x => x/b^d = x%b^(n-d)) ∪
    (univ.biUnion fun i : Fin j =>
      (U.filter fun x => x/b^d = f i%b^(n-d)) ∪
      (U.filter fun x => f i/b^d = x%b^(n-d)))
  have bd (d : ℕ) (hd : d ∈ J) : (bad d).card ≤ (2*j+1)*b^d := by
    obtain ⟨hd1,hd2⟩ := mem_Ico.mp hd
    refine (card_union_le _ _).trans ((Nat.add_le_add (periodic_count hb hd1 _ hU)
      (card_biUnion_le.trans (sum_le_sum fun i _ => (card_union_le _ _).trans
      (Nat.add_le_add (fix_high hb _ _) (fix_low hb (by omega) _ hU _))))).trans_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  let R := (J.biUnion bad) ∪ univ.image f
  have hr' : R.card ≤ (2*j+1)*(∑ d ∈ Ico 1 h, b^d) + j := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (card_image_le.trans (by simp)))
    rw [Finset.mul_sum]
    exact card_biUnion_le.trans (sum_le_sum bd)
  refine ⟨U \ R, (show r ≤ U.card - R.card by omega).trans (le_card_sdiff _ _),?_⟩
  intro x hx
  obtain ⟨hu,hnr⟩ := mem_sdiff.mp hx
  have nb (d : ℕ) (hd : 0 < d) (hl : d < h) : x ∉ bad d :=
    fun hc => hnr (mem_union_left _ (mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨hd,hl⟩,hc⟩))
  refine ⟨hu,fun i he => hnr (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,he.symm⟩)),
    fun d hd hl he => nb d hd hl (mem_union_left _ (mem_filter.mpr ⟨hu,he⟩)),?_,?_⟩
  · intro i d hd hl he
    exact nb d hd hl (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨hu,he⟩)⟩))
  · intro i d hd hl he
    exact nb d hd hl (mem_union_right _ (mem_biUnion.mpr
      ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨hu,he⟩)⟩))

end SDig

namespace SDig

/-- Lower bound on ordered tuples of distinct nonoverlapping words.
A tuple is grown by prepending one fresh word to a shorter tuple. -/
theorem many_tuples {b n h s r : ℕ} (hb : 2 ≤ b) (hh : h ≤ n) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u < b^n)
    (hr : ∀ j < s, r + (2*j+1)*(∑ d ∈ Ico 1 h, b^d) + j ≤ U.card) :
    ∃ T : Finset (Fin s → ℕ), r^s ≤ T.card ∧
      ∀ f ∈ T, (∀ i, f i ∈ U) ∧ Function.Injective f ∧
        ∀ i j d, 0 < d → d < h → f i/b^d ≠ f j%b^(n-d) := by
  classical
  induction s with
  | zero =>
    refine ⟨{Fin.elim0},by simp,fun f _ => ?_⟩
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ j ih =>
    obtain ⟨T, ht, hT⟩ := ih (fun i hi => hr i (by omega))
    choose next hn hn' using fun f : Fin j → ℕ => fresh_word hb hh U hU f (hr j (by omega))
    let add : (Σ _ : Fin j → ℕ, ℕ) → (Fin (j+1) → ℕ) :=
      fun v => Fin.cons v.2 v.1
    have inj : Function.Injective add := by
      rintro ⟨f,a⟩ ⟨g,c⟩ eq
      have e : a = c := congrFun eq 0
      have e' : f = g := funext fun i => congrFun eq i.succ
      rw [e,e']
    refine ⟨(T.sigma next).image add,?_,?_⟩
    · rw [card_image_of_injective _ inj,card_sigma,pow_succ]
      exact (Nat.mul_le_mul_right r ht).trans
        ((sum_const_nat (s := T) (f := fun _ => r) (fun _ _ => rfl)).ge.trans
          (sum_le_sum fun f _ => hn f))
    · intro z hz
      obtain ⟨⟨f,x⟩, hv,rfl⟩ := mem_image.mp hz
      obtain ⟨hf,hx⟩ := mem_sigma.mp hv
      obtain ⟨hm,hi,hp⟩ := hT f hf
      obtain ⟨hu,he,hs,ha,hb'⟩ := hn' f x hx
      refine ⟨?_,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hu
        | succ i => exact hm i
      · intro i k eq
        cases i using Fin.cases <;> cases k using Fin.cases <;>
          simp only [add, Fin.cons_zero, Fin.cons_succ] at eq
        · rfl
        · exact False.elim (he _ eq)
        · exact False.elim (he _ eq.symm)
        · rw [hi eq]
      · intro i k
        cases i using Fin.cases <;> cases k using Fin.cases <;>
          simp only [add, Fin.cons_zero, Fin.cons_succ]
        · exact hs
        · exact ha _
        · exact hb' _
        · exact hp _ _

theorem enumerate_tests {α : Type} (C : Finset α) (val : α → Finset ℕ) :
    ∃ T : ℕ → Finset ℕ, (∀ i < C.card, ∃ f ∈ C, T i = val f) ∧
      ∀ (U : Finset ℕ) (P : Finset α), P ⊆ C → (∀ f ∈ P, val f ⊆ U) →
        P.card ≤ ((range C.card).filter fun i => T i ⊆ U).card := by
  classical
  let T (i : ℕ) := if hi : i < C.card then val (C.equivFin.symm ⟨i,hi⟩).val else ∅
  refine ⟨T,fun i hi => ⟨_,(C.equivFin.symm ⟨i,hi⟩).prop,by simp [T,hi]⟩,?_⟩
  intro U P hs hp
  let f (x : α) : ℕ := if h : x ∈ C then (C.equivFin ⟨x,h⟩).val else 0
  apply card_le_card_of_injOn f
  · intro x hx
    have h : x ∈ C := hs hx
    have hf : f x < C.card := by simp [f,h]
    refine mem_filter.mpr ⟨mem_range.mpr hf,?_⟩
    rw [show T (f x) = val x by simp [T,f,h]]
    exact hp _ hx
  · intro x hx y hy he
    have hx' := hs (show x ∈ P from hx)
    have hy' := hs (show y ∈ P from hy)
    have h : C.equivFin ⟨x,hx'⟩ = C.equivFin ⟨y,hy'⟩ := Fin.ext (by simpa [f,hx',hy'] using he)
    exact congrArg Subtype.val (C.equivFin.injective h)

theorem tuple_tests {b n h s M m J : ℕ}
    (hb : 2 ≤ b) (hh : h ≤ n) (hs : 1 ≤ s) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u < b^n) (hu : U.card ≤ M)
    (hj : J = (2*s-1)*(∑ d ∈ Ico 1 h, b^d) + (s-1)) (hm : J ≤ m) :
    ∃ (t : ℕ) (T : ℕ → Finset ℕ), t ≤ M^s ∧
      (∀ i < t, T i ⊆ U ∧ (T i).card = s ∧
        ∀ u ∈ T i, ∀ v ∈ T i, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d)) ∧
      ∀ V ⊆ U, m < V.card →
        (m+1-J)^s ≤ ((range t).filter fun i => T i ⊆ V).card := by
  classical
  let C := (Fintype.piFinset (fun _ : Fin s => U)).filter fun f =>
    Function.Injective f ∧ ∀ i j d, 0 < d → d < h → f i/b^d ≠ f j%b^(n-d)
  let val (f : Fin s → ℕ) := univ.image f
  obtain ⟨T,ht,ht'⟩ := enumerate_tests C val
  refine ⟨C.card,T,?_,?_,?_⟩
  · apply (card_filter_le _ _).trans
    rw [Fintype.card_piFinset, prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left hu _
  · intro i hi
    obtain ⟨f,hf,he⟩ := ht i hi
    obtain ⟨hu,hf,havoid⟩ := mem_filter.mp hf
    rw [he]
    refine ⟨?_,?_,?_⟩
    · intro x hx
      obtain ⟨j,-,rfl⟩ := mem_image.mp hx
      exact Fintype.mem_piFinset.mp hu j
    · rw [show val f = univ.image f by rfl, card_image_of_injective _ hf,card_univ,
        Fintype.card_fin]
    · intro x hx y hy
      obtain ⟨a,-,rfl⟩ := mem_image.mp hx
      obtain ⟨c,-,rfl⟩ := mem_image.mp hy
      exact havoid a c
  · intro V hsub hbig
    have hreq : ∀ j < s, (m+1-J) + (2*j+1)*(∑ d ∈ Ico 1 h,b^d) + j ≤ V.card := by
      intro j hj'
      have hmul := Nat.mul_le_mul_right (∑ d ∈ Ico 1 h,b^d)
        (show 2*j+1 ≤ 2*s-1 by omega)
      omega
    obtain ⟨P,hp,hP⟩ := many_tuples hb hh V (fun u h => hU u (hsub h)) hreq
    refine hp.trans (ht' V P ?_ ?_)
    · intro f hf
      exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => hsub ((hP f hf).1 i)), (hP f hf).2⟩
    · intro f hf x hx
      obtain ⟨i,-,rfl⟩ := mem_image.mp hx
      exact (hP f hf).1 i

end SDig

namespace SDig

theorem floor_drop (x : ℝ) {b : ℕ} (hb : 0 < b) (r i : ℕ) :
    ⌊x*(b:ℝ)^(i+r)⌋₊ / b^r = ⌊x*(b:ℝ)^i⌋₊ := by
  rw [← Nat.floor_div_natCast,Nat.cast_pow,pow_add,← mul_assoc,
    mul_div_cancel_right₀ _ (pow_ne_zero r (Nat.cast_ne_zero.mpr hb.ne'))]

theorem read_segment (x : ℝ) {b : ℕ} (hb : 0 < b) {L i j n : ℕ}
    (hi : i+n ≤ L) :
    ⌊x*(b:ℝ)^(j+L)⌋₊ % b^L / b^i % b^n =
      ⌊x*(b:ℝ)^((j+L-(i+n))+n)⌋₊ % b^n := by
  rw [read_low hi]
  have eq := floor_drop x hb i (j+L-(i+n)+n)
  rw [show j+L-(i+n)+n+i=j+L by omega] at eq
  rw [eq]

/-- The integer inequalities for one half-open cell to lie inside another
avoid endpoint ambiguity, including the terminating convention. -/
theorem cell_inside {p q a d : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hl : d*p ≤ a*q) (hr : (a+1)*q ≤ (d+1)*p)
    {x : ℝ} (hx : 0 ≤ x) (hf : ⌊x*(p:ℝ)⌋₊ = a) :
    ⌊x*(q:ℝ)⌋₊ = d := by
  have hp' : (0:ℝ)<p := by exact_mod_cast hp
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  obtain ⟨h1,h2⟩ := (Nat.floor_eq_iff (by positivity : 0 ≤ x*(p:ℝ))).mp hf
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ x*(q:ℝ))).mpr
  constructor
  · apply (mul_le_mul_iff_left₀ hp').mp
    calc
      (d:ℝ)*p ≤ (a:ℝ)*q := by exact_mod_cast hl
      _ ≤ (x*p)*q := mul_le_mul_of_nonneg_right h1 hq'.le
      _ = (x*q)*p := by ring
  · apply (mul_lt_mul_iff_left₀ hp').mp
    calc
      x*q*p = x*p*q := by ring
      _ < ((a:ℝ)+1)*q := mul_lt_mul_of_pos_right h2 hq'
      _ ≤ ((d:ℝ)+1)*p := by exact_mod_cast hr

theorem dyadic_prefix {t l a y : ℕ} {x : ℝ} (hy : y < 2^l)
    (he : ⌊x*(2:ℝ)^(t+l)⌋₊ = a*2^l+y) : ⌊x*(2:ℝ)^t⌋₊ = a := by
  have fe := floor_drop x (by decide : 0<(2:ℕ)) l t
  push_cast at fe
  rw [← fe,he,Nat.add_comm, mul_comm a,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hy,zero_add]

theorem missing_bound
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L t a w : ℕ} (hw : w ∈ M b n L t a) : w < b^n :=
  ((hm _ _ _ _ _ _).mp hw).1

theorem missing_sub
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    (b n L t l a y : ℕ) (hy : y < 2^l) :
    M b n L (t+l) (a*2^l+y) ⊆ M b n L t a := by
  intro w hw
  obtain ⟨h1,x,hx,he,h0⟩ := (hm _ _ _ _ _ _).mp hw
  exact (hm _ _ _ _ _ _).mpr ⟨h1,x,hx,dyadic_prefix hy he,h0⟩

end SDig

namespace SDig

/-! Compare a uniform choice among D children at depth P*D with a window
ending at depth E in another base. The parent is the cell of index a. -/

theorem span_bound {P : ℕ} (hp : 0 < P) (a B : ℕ) :
    (((a+1)*B/P-a*B/P)*P ≤ B+P) ∧
    ((Icc (a*B/P) ((a+1)*B/P)).card*P ≤ B+2*P) := by
  have h1 := Nat.div_mul_le_self ((a+1)*B) P
  have h2 := Nat.lt_div_mul_add (a := a*B) hp
  rw [add_mul,one_mul] at h1
  rw [Nat.card_Icc,Nat.sub_mul,Nat.sub_mul,Nat.add_mul,one_mul]
  simp only [Nat.add_mul,one_mul]
  omega

theorem parent_split {P D : ℕ} (hd : 0 < D) (a E : ℕ) :
    a*D*E/(P*D) = a*E/P := by
  rw [mul_right_comm a D E,Nat.mul_div_mul_right _ _ hd]

theorem parent_range {P D a y : ℕ} (hd : 0 < D) (hy : y < D) (B : ℕ) :
    (a*D+y)*B/(P*D) ∈ Icc (a*B/P) ((a+1)*B/P) := by
  rw [mem_Icc,← parent_split (P := P) hd a B,← parent_split (P := P) hd (a+1) B]
  exact ⟨Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega)),
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by rw [Nat.add_mul,one_mul]; omega))⟩

theorem unstable_bound {P D E a : ℕ} (hp : 0 < P) (hd : 0 < D)
    (Q : Finset ℕ) (he : ∀ y ∈ Q, y < D)
    (hbad : ∀ y ∈ Q, ((a*D+y)*E/(P*D)+1)*(P*D) < (a*D+y+1)*E) :
    Q.card * P ≤ E + P := by
  let z (y : ℕ) := (a*D+y)*E/(P*D)
  have ht : StrictMonoOn z (↑Q : Set ℕ) := by
    intro x hx y _ hxy
    have hle : a*D+x+1 ≤ a*D+y := by omega
    have h := (hbad x hx).trans_le (Nat.mul_le_mul_right E hle)
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos hp hd)).mpr h.le
  have hsub : Set.MapsTo z (↑Q : Set ℕ) (↑(Ico (a*E/P) ((a+1)*E/P)) : Set ℕ) := by
    intro y hy
    have hv := he y hy
    apply Finset.mem_coe.mpr
    refine mem_Ico.mpr ⟨(mem_Icc.mp (parent_range hd hv E)).1,?_⟩
    rw [← parent_split (P := P) hd (a+1) E]
    have hle : a*D+y+1 ≤ (a+1)*D := by rw [Nat.add_mul,one_mul]; omega
    exact (Nat.le_div_iff_mul_le (Nat.mul_pos hp hd)).mpr
      ((hbad y hy).trans_le (Nat.mul_le_mul_right E hle)).le
  have hh := card_le_card_of_injOn z hsub ht.injOn
  rw [Nat.card_Ico] at hh
  exact (Nat.mul_le_mul_right P hh).trans (span_bound hp _ _).1

/-- Expand each child into E integer subcells. On a stable child the quotient
by P*D is fixed. This counts digits on half-open intervals without a random
real variable or any need to ignore endpoints. -/
theorem stable_count {P D a B K : ℕ} (hp : 0 < P) (hd : 0 < D)
    (hb : 0 < B) (hk : 0 < K)
    (Q U : Finset ℕ) (he : ∀ y ∈ Q, y < D)
    (hst : ∀ y ∈ Q, (a*D+y+1)*(B*K) ≤ ((a*D+y)*(B*K)/(P*D)+1)*(P*D))
    (hu : ∀ y ∈ Q, (a*D+y)*(B*K)/(P*D)%K ∈ U) :
    Q.card * (B*K) ≤ (B+2*P) * U.card * D := by
  let E := B*K
  let X := Q ×ˢ range E
  let Z := Icc (a*B/P) ((a+1)*B/P)
  let N (v : ℕ × ℕ) := (a*D+v.1)*E+v.2
  let u (v : ℕ × ℕ) := N v/(P*D)
  let enc (v : ℕ × ℕ) := (u v/K, u v%K, N v%(P*D))
  have hi (v : ℕ × ℕ) (hv : v ∈ X) : N v/E = a*D+v.1 := by
    unfold N
    rw [add_comm,mul_comm _ E, Nat.add_mul_div_left _ _ (Nat.mul_pos hb hk),
      Nat.div_eq_of_lt (mem_range.mp (mem_product.mp hv).2), zero_add]
  have uf (v : ℕ × ℕ) (hv : v ∈ X) : u v = (a*D+v.1)*E/(P*D) := by
    refine le_antisymm ?_ (Nat.div_le_div_right (Nat.le_add_right _ _))
    have ht : v.2 < E := mem_range.mp (mem_product.mp hv).2
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hd)).mpr
    apply lt_of_lt_of_le _ (hst v.1 (mem_product.mp hv).1)
    change (a*D+v.1)*E+v.2 < (a*D+v.1+1)*E
    rw [Nat.add_mul _ 1, one_mul]
    omega
  have hmap : Set.MapsTo enc (↑X : Set (ℕ × ℕ))
      (↑(Z ×ˢ U ×ˢ range (P*D)) : Set (ℕ × ℕ × ℕ)) := by
    intro v hv
    have hy := (mem_product.mp hv).1
    refine Finset.mem_coe.mpr (mem_product.mpr ⟨?_,mem_product.mpr ⟨?_,
      mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos hp hd))⟩⟩)
    · change u v/K ∈ Z
      rw [uf v hv, Nat.div_div_eq_div_mul, show (a*D+v.1)*E=(a*D+v.1)*B*K by
        unfold E; ring, Nat.mul_div_mul_right _ _ hk]
      exact parent_range hd (he _ hy) B
    · change u v%K ∈ U
      rw [uf v hv]
      exact hu _ hy
  have inj : Set.InjOn enc (↑X : Set (ℕ × ℕ)) := by
    intro v hv w hw eq
    have e : u v = u w := equate_parts (congrArg (fun y => y.2.1) eq) (congrArg Prod.fst eq)
    have e' : N v = N w := equate_parts (congrArg (fun y => y.2.2) eq) e
    have ez := congrArg (fun z => z/E) e'
    change N v/E = N w/E at ez
    rw [hi v hv,hi w hw] at ez
    have e1 := Nat.add_left_cancel ez
    unfold N at e'
    rw [e1] at e'
    exact Prod.ext e1 (Nat.add_left_cancel e')
  have hs := card_le_card_of_injOn enc hmap inj
  simp only [X,card_product,card_range] at hs
  apply hs.trans
  calc
    _ = Z.card*P * U.card * D := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (span_bound hp a B).2)

end SDig

namespace SDig

theorem grid_error {P D E C G : ℕ} (hp : 0 < P) (hg : 0 < G)
    (hl : P ≤ E) (hr : E*G ≤ P*D) (hc : C*P ≤ E+P) :
    (C:ℝ) ≤ D*(2/(G:ℝ)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have ha : C*G ≤ D*2 := by
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = C*P*G := by ring
      _ ≤ (E+P)*G := Nat.mul_le_mul_right _ hc
      _ ≤ (E+E)*G := Nat.mul_le_mul_right _ (by omega)
      _ = E*G+E*G := by ring
      _ ≤ P*D+P*D := by omega
      _ = _ := by ring
  exact_mod_cast ha

theorem grid_distortion {P D B K C U G : ℕ} {z : ℝ}
    (hb : 0 < B) (hk : 0 < K) (hg : 0 < G)
    (hl : P*G ≤ B) (hc : C*(B*K) ≤ (B+2*P)*U*D)
    (hu : (U:ℝ) ≤ K*z) :
    (C:ℝ) ≤ D*((1+2/(G:ℝ))*z) := by
  have h₀ : (B:ℝ)+2*P ≤ B*(1+2/(G:ℝ)) := by
    rw [mul_add,mul_one,add_le_add_iff_left,← mul_div_assoc,
      le_div_iff₀ (by positivity),mul_assoc]
    rw [mul_comm (B:ℝ)]
    gcongr
    exact_mod_cast hl
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (B:ℝ)*K)).mp
  calc
    _ ≤ ((B:ℝ)+2*P)*U*D := by exact_mod_cast hc
    _ ≤ (B*(1+2/(G:ℝ)))*(K*z)*D :=
      mul_le_mul_of_nonneg_right (mul_le_mul h₀ hu (by positivity) (by positivity))
        (by positivity)
    _ = _ := by ring

theorem read_stable
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L t l a y j r : ℕ}
    (hb : 2 ≤ b) (hlen : j+r ≤ L)
    (hst : (a*2^l+y+1)*(b^j*b^r) ≤
      ((a*2^l+y)*(b^j*b^r)/(2^t*2^l)+1)*(2^t*2^l))
    {H : Finset ℕ} (hs : H ⊆ M b n L (t+l) (a*2^l+y)) :
    ∀ i, i+n ≤ r → (a*2^l+y)*(b^j*b^r)/(2^t*2^l)%b^r/b^i%b^n ∉ H := by
  intro i hi h
  obtain ⟨-,x,hx,he,hmiss⟩ := (hm _ _ _ _ _ _).mp (hs h)
  have h₀ : 0 < b := by omega
  have hc := cell_inside (p := 2^t*2^l) (q := b^j*b^r) (by positivity) (by positivity)
    (Nat.div_mul_le_self _ _) hst hx (by push_cast; rw [← pow_add]; exact he)
  push_cast at hc
  rw [← pow_add] at hc
  apply hmiss (j+r-(i+n)) (by omega)
  rw [← hc,read_segment x h₀ hi]

theorem window
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L t l a g j r : ℕ} {k : ℝ}
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hlen : j+r ≤ L)
    (hl : 2^t*2^g ≤ b^j) (hr : b^j*b^r*2^g ≤ 2^t*2^l)
    (hk : k ≤ ((r+1-n:ℕ):ℝ)) :
    ∃ Bad : Finset ℕ, (Bad.card:ℝ) ≤ (2:ℝ)^l*(2/(2:ℝ)^g) ∧
      ∀ (H : Finset ℕ) (h : ℕ), 1 ≤ h → h ≤ n →
        (∀ w ∈ H, w < b^n) →
        (∀ u ∈ H, ∀ v ∈ H, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d)) →
        let A := b^(h-1)*(b-1)
        let rate := (H.card:ℝ)*A/((b:ℝ)^n*(A+H.card : ℝ))
        (((range (2^l)).filter (fun y =>
          y ∉ Bad ∧ H ⊆ M b n L (t+l) (a*2^l+y))).card:ℝ) ≤
            (2:ℝ)^l*((1+2/(2:ℝ)^g)*Real.exp (-k*rate)) := by
  classical
  let P := 2^t
  let D := 2^l
  let B := b^j
  let K := b^r
  let G := 2^g
  let Bad := (range D).filter (fun y => ((a*D+y)*(B*K)/(P*D)+1)*(P*D) < (a*D+y+1)*(B*K))
  have hb₀ : 0 < b := by omega
  have hP : 0 < P := by unfold P; positivity
  have hD : 0 < D := by unfold D; positivity
  have hG : 0 < G := by unfold G; positivity
  have hK : 0 < K := by unfold K; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨Bad,?_,?_⟩
  · have hbad := unstable_bound (a := a) (E := B*K) hP hD Bad
      (fun _ h => mem_range.mp (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    have hw : P ≤ B*K := (Nat.le_mul_of_pos_right P hG).trans
      (hl.trans (Nat.le_mul_of_pos_right B hK))
    simpa only [D,G,Nat.cast_pow,Nat.cast_ofNat] using grid_error hP hG hw hr hbad
  intro H h hh hu hH hov A rate
  let Q := (range D).filter (fun y => y ∉ Bad ∧ H ⊆ M b n L (t+l) (a*D+y))
  let U := (range K).filter (fun x => ∀ i, i+n ≤ r → x/b^i % b^n ∉ H)
  have hst (y : ℕ) (hy : y ∈ Q) :
      (a*D+y+1)*(B*K) ≤ ((a*D+y)*(B*K)/(P*D)+1)*(P*D) := by
    obtain ⟨hx,hnot,-⟩ := mem_filter.mp hy
    exact le_of_not_gt fun h => hnot (mem_filter.mpr ⟨hx,h⟩)
  have hq := stable_count (a := a) hP hD hB hK Q U
    (fun _ h => mem_range.mp (mem_filter.mp h).1) hst (fun y hy =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hK),
        read_stable M hm hb hlen (hst y hy) (mem_filter.mp hy).2.2⟩)
  have hw : (U.card:ℝ) ≤ K*Real.exp (-k*rate) := by
    have hf := uniform_string hb hn hh hu hH hov (L := r) U
      (fun _ h => mem_range.mp (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
    apply hf.trans
    change (b:ℝ)^r * Real.exp (-((r+1-n:ℕ):ℝ)*rate) ≤ _
    rw [show (K:ℝ) = (b:ℝ)^r by simp only [K,Nat.cast_pow]]
    have hp : 0 ≤ rate := by unfold rate; positivity
    gcongr
  simpa only [Q,D,G,Nat.cast_pow,Nat.cast_ofNat] using grid_distortion hB hK hG hl hq hw

end SDig

namespace SDig

theorem bits_ge {b : ℕ} (hb : 2 ≤ b) : 1 ≤ Real.logb 2 b := by
  rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)]
  apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
  exact_mod_cast hb

theorem base_le_base {b c j r : ℕ} (hb : 0 < b) (hc : 0 < c) :
    b^j ≤ c^r ↔ (j:ℝ)*Real.logb 2 b ≤ (r:ℝ)*Real.logb 2 c := by
  rw [← Real.logb_pow,← Real.logb_pow,Real.logb_le_logb (by norm_num : (1:ℝ)<2)
    (by positivity) (by positivity)]
  norm_cast

theorem window_places {b n L t l g D : ℕ} {k : ℝ} (hb : 2 ≤ b)
    (hd : (D:ℝ) ≤ L*Real.logb 2 b) (hk : 0 < k)
    (hw : k ≤ ((min (D-t) l : ℕ) - 2*(g:ℝ))/Real.logb 2 b - (n+1:ℝ)) :
    ∃ j r : ℕ, j+r ≤ L ∧ 2^t*2^g ≤ b^j ∧ b^j*b^r*2^g ≤ 2^t*2^l ∧
      k ≤ ((r+1-n:ℕ):ℝ) := by
  let E := Real.logb 2 b
  have hE : 0 < E := zero_lt_one.trans_le (bits_ge hb)
  let f := min (D-t) l
  let j := ⌈((t:ℝ)+g)/E⌉₊
  let u := ⌊((t:ℝ)+f-g)/E⌋₊
  have hm : (2:ℝ)*g < f := by
    have hp : 0 < ((f:ℝ) - 2*(g:ℝ))/E := by
      change k ≤ ((f:ℝ)-2*g)/E - (n+1:ℝ) at hw
      linarith
    exact sub_pos.mp ((div_pos_iff_of_pos_right hE).mp hp)
  have hfn : 0 < f := by exact_mod_cast (show (0:ℝ)<f by linarith)
  have ht : t+f ≤ D := by unfold f at *; omega
  have hj : ((t:ℝ)+g)/E ≤ j := Nat.le_ceil _
  have hj' : (j:ℝ) < ((t:ℝ)+g)/E+1 := Nat.ceil_lt_add_one (by positivity)
  have hu : (u:ℝ) ≤ ((t:ℝ)+f-g)/E :=
    Nat.floor_le (div_nonneg (by linarith) hE.le)
  have hu' : ((t:ℝ)+f-g)/E < (u:ℝ)+1 := Nat.lt_floor_add_one _
  have ha : k < (u:ℝ) - j + 1 - n := by
    change k ≤ ((f:ℝ)-2*g)/E - (n+1:ℝ) at hw
    have id : ((t:ℝ)+f-g)/E - ((t:ℝ)+g)/E = ((f:ℝ)-2*g)/E := by ring
    linarith
  have hju : j ≤ u := by
    have : (j:ℝ)<u+1 := by linarith
    exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hjb := (div_le_iff₀ hE).mp hj
  have hub := (le_div_iff₀ hE).mp hu
  have hb' : 0 < b := by omega
  refine ⟨j,u-j,?_,?_,?_,?_⟩
  · rw [Nat.add_sub_of_le hju]
    have h₀ : (t:ℝ)+f ≤ D := by exact_mod_cast ht
    change (D:ℝ) ≤ L*E at hd
    have : (u:ℝ) ≤ L := (mul_le_mul_iff_left₀ hE).mp (by linarith)
    exact_mod_cast this
  · rw [← pow_add,(base_le_base (by decide) hb'),Nat.cast_ofNat,Real.logb_self_eq_one (by norm_num),
      mul_one,Nat.cast_add]
    exact hjb
  · rw [← pow_add,Nat.add_sub_of_le hju,← pow_add]
    have hb₀ : (0:ℝ)<b := by exact_mod_cast hb'
    have he : (b:ℝ)^u*2^g ≤ 2^(t+l) := by
      rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
        Real.logb_pow,Real.logb_self_eq_one (by norm_num),Nat.cast_add,mul_one,mul_one]
      have hf : (f:ℝ) ≤ l := by exact_mod_cast min_le_right (D-t) l
      change (u:ℝ)*E+g ≤ t+l
      linarith
    exact_mod_cast he
  · have ha' : (n:ℝ) < (u:ℝ)-j+1 := by linarith
    have hl : n ≤ u-j+1 := by
      have h₀ : (n:ℝ) ≤ ((u-j+1:ℕ):ℝ) := by
        rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub hju]
        exact ha'.le
      exact_mod_cast h₀
    rw [Nat.cast_sub hl,Nat.cast_add,Nat.cast_sub hju,Nat.cast_one]
    exact ha.le

theorem sample
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L t l a g D : ℕ} {k : ℝ}
    (hb : 2 ≤ b) (hn : 1 ≤ n) (hd : (D:ℝ) ≤ L*Real.logb 2 b)
    (hw : k ≤ 0 ∨ k ≤ ((min (D-t) l : ℕ) - 2*(g:ℝ))/Real.logb 2 b - (n+1:ℝ)) :
    ∃ Bad : Finset ℕ, (Bad.card:ℝ) ≤ (2:ℝ)^l*(2/(2:ℝ)^g) ∧
      ∀ (H : Finset ℕ) (h : ℕ), 1 ≤ h → h ≤ n →
        (∀ w ∈ H, w < b^n) →
        (∀ u ∈ H, ∀ v ∈ H, ∀ d, 0 < d → d < h → u/b^d ≠ v%b^(n-d)) →
        let A := b^(h-1)*(b-1)
        let rate := (H.card:ℝ)*A/((b:ℝ)^n*(A+H.card : ℝ))
        (((range (2^l)).filter (fun y =>
          y ∉ Bad ∧ H ⊆ M b n L (t+l) (a*2^l+y))).card:ℝ) ≤
            (2:ℝ)^l*((1+2/(2:ℝ)^g)*Real.exp (-k*rate)) := by
  by_cases hk : 0 < k
  · obtain ⟨j,r,hlen,hl,hr,hk'⟩ := window_places hb hd hk (hw.resolve_left hk.not_ge)
    exact window M hm hb hn hlen hl hr hk'
  refine ⟨∅, by simp only [card_empty,Nat.cast_zero]; positivity,?_⟩
  intro H h _ _ _ _ A rate
  have hp : 0 ≤ rate := by unfold rate; positivity
  have h₀ : (1:ℝ) ≤ Real.exp (-k*rate) :=
    Real.one_le_exp_iff.mpr (mul_nonneg (neg_nonneg.mpr (le_of_not_gt hk)) hp)
  have hf : (1:ℝ) ≤ 1+2/(2:ℝ)^g := le_add_of_nonneg_right (by positivity)
  refine le_trans (b := (2:ℝ)^l) ?_ (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le hf h₀))
  suffices ∀ Q : Finset ℕ, Q ⊆ range (2^l) → (Q.card : ℝ) ≤ (2:ℝ)^l from
    this _ (filter_subset _ _)
  intro Q hq
  exact_mod_cast (card_le_card hq).trans_eq (card_range _)

end SDig

namespace SDig

theorem room_for_cell {p q : ℕ} (hp : 0 < p) (h : 2*p ≤ q) (a : ℕ) :
    ∃ d : ℕ, a*q ≤ d*p ∧ (d+1)*p ≤ (a+1)*q := by
  have h₁ := Nat.lt_div_mul_add (a := a*q) hp
  have h₂ := Nat.div_mul_le_self (a*q) p
  refine ⟨a*q/p+1,?_,?_⟩ <;> simp only [Nat.add_mul,one_mul] <;> omega

theorem insert_words {b n : ℕ}
    (S : Finset ℕ) (hs : ∀ w ∈ S, w < b^n) :
    ∃ v : ℕ, v < b^(S.card*n) ∧ ∀ w ∈ S, ∃ i, i+n ≤ S.card*n ∧ v/b^i%b^n = w := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨v,hv,hw⟩ := ih fun w h => hs _ (mem_insert_of_mem h)
    have hi := concat_split (hs x (mem_insert_self x S)) hv
    rw [card_insert_of_notMem hx,add_mul,one_mul,add_comm (S.card*n)]
    refine ⟨x+b^n*v,by rw [pow_add]; exact hi.1,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact ⟨0,by omega,by simpa only [pow_zero,Nat.div_one] using hi.2.1⟩
    obtain ⟨i,hl,hi'⟩ := hw y hy
    exact ⟨n+i,by omega,by rw [← read_shift,hi.2.2,hi']⟩

theorem slot_child {b m n t l r : ℕ} (hb : 0 < b) (a v : ℕ)
    (hl : 2*2^t ≤ b^r) (hr : 2*b^(r+m*n) ≤ 2^(t+l)) (hv : v < b^(m*n)) :
    ∃ y < 2^l, ∀ x : ℝ, 0 ≤ x → ⌊x*(2:ℝ)^(t+l)⌋₊ = a*2^l+y →
      ⌊x*(b:ℝ)^(r+m*n)⌋₊ % b^(m*n) = v := by
  obtain ⟨c,hc,hc'⟩ := room_for_cell (by positivity) hl a
  let u := v+b^(m*n)*c
  have hu : u%b^(m*n) = v := (concat_split hv (Nat.lt_succ_self c)).2.1
  obtain ⟨e,he,he'⟩ := room_for_cell (by positivity) hr u
  have h₁ : a*2^l ≤ e := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^(r+m*n) by positivity)
    calc
      _ = a*b^r*(b^(m*n)*2^l) := by rw [pow_add]; ring
      _ ≤ c*2^t*(b^(m*n)*2^l) := Nat.mul_le_mul_right _ hc
      _ = (b^(m*n)*c)*2^(t+l) := by rw [pow_add]; ring
      _ ≤ u*2^(t+l) := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      _ ≤ _ := he
  have h₂ : e+1 ≤ (a+1)*2^l := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b^(r+m*n) by positivity)
    calc
      _ ≤ (u+1)*2^(t+l) := he'
      _ ≤ (b^(m*n)*(c+1))*2^(t+l) := Nat.mul_le_mul_right _ (by
        unfold u; rw [Nat.mul_add,mul_one]; omega)
      _ = (c+1)*2^t*(b^(m*n)*2^l) := by rw [pow_add]; ring
      _ ≤ (a+1)*b^r*(b^(m*n)*2^l) := Nat.mul_le_mul_right _ hc'
      _ = _ := by rw [pow_add]; ring
  rw [add_mul,one_mul] at h₂
  refine ⟨e-a*2^l,by omega,?_⟩
  intro x hx heq
  rw [Nat.add_sub_of_le h₁] at heq
  have ht := cell_inside (by positivity) (by positivity) he he' hx (by simpa using heq)
  push_cast at ht
  rw [ht,hu]

theorem slot_length {b m n t l L : ℕ} (hb : 2 ≤ b)
    (hc : (((m*n+1 : ℕ):ℝ)*Real.logb 2 b)+3 ≤ l)
    (hd : (t:ℝ)+l ≤ L*Real.logb 2 b) :
    ∃ r : ℕ, 2*2^t ≤ b^r ∧ 2*b^(r+m*n) ≤ 2^(t+l) ∧ r+m*n ≤ L := by
  let E := Real.logb 2 b
  have hE : 0 < E := zero_lt_one.trans_le (bits_ge hb)
  let r := ⌈((t:ℝ)+1)/E⌉₊
  have h₁ : ((t:ℝ)+1)/E ≤ r := Nat.le_ceil _
  have h₂ : (r:ℝ) < ((t:ℝ)+1)/E+1 := Nat.ceil_lt_add_one (by positivity)
  have hr := (div_le_iff₀ hE).mp h₁
  have hr' := (lt_div_iff₀ hE).mp (show ((r:ℝ)-1) < ((t:ℝ)+1)/E by linarith)
  change (((m*n+1 : ℕ):ℝ)*E)+3 ≤ l at hc
  change (t:ℝ)+l ≤ L*E at hd
  have hb₀ : 0 < b := by omega
  have h : (1:ℝ)+((r+m*n:ℕ):ℝ)*E ≤ (t:ℝ)+l := by
    rw [Nat.cast_add,Nat.cast_one] at hc
    rw [Nat.cast_add]
    linarith
  refine ⟨r,?_,?_,?_⟩
  · rw [← pow_succ',(base_le_base (by decide) hb₀),Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_add,Nat.cast_one]
    exact hr
  · have h' : (2:ℝ)*(b:ℝ)^(r+m*n) ≤ 2^(t+l) := by
      rw [← Real.logb_le_logb (by norm_num : (1:ℝ)<2) (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),Real.logb_pow,Real.logb_pow,
        Real.logb_self_eq_one (by norm_num),Nat.cast_add (R := ℝ) t l,mul_one]
      exact h
    exact_mod_cast h'
  · have h' : ((r+m*n:ℕ):ℝ) ≤ L := (mul_le_mul_iff_left₀ hE).mp (by linarith)
    exact_mod_cast h'

theorem repair
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L t l a m : ℕ} (hb : 2 ≤ b)
    (hu : (M b n L t a).card ≤ m)
    (hc : m = 0 ∨ ((((m*n+1:ℕ):ℝ)*Real.logb 2 b)+3 ≤ l ∧
      (t:ℝ)+l ≤ L*Real.logb 2 b)) :
    ∃ y < 2^l, M b n L (t+l) (a*2^l+y) = ∅ := by
  rcases hc with rfl|⟨hc,hd⟩
  · refine ⟨0,by positivity,?_⟩
    exact card_eq_zero.mp (Nat.eq_zero_of_le_zero
      ((card_le_card (missing_sub M hm b n L t l a 0 (by positivity))).trans hu))
  have hb₀ : 0 < b := by omega
  obtain ⟨r,hl,hr,hlen⟩ := slot_length hb hc hd
  obtain ⟨v,hv,hw⟩ := insert_words (M b n L t a) (fun _ h => missing_bound M hm h)
  have hl' := Nat.mul_le_mul_right n hu
  obtain ⟨y,hy,he⟩ := slot_child hb₀ a v hl hr
    (hv.trans_le (Nat.pow_le_pow_right hb₀ hl'))
  refine ⟨y,hy,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro w h
  obtain ⟨i,hi,hi'⟩ := hw w (missing_sub M hm b n L t l a y hy h)
  obtain ⟨-,x,hx,hf,hs⟩ := (hm _ _ _ _ _ _).mp h
  apply hs (r+m*n-(i+n)) (by omega)
  rw [← hi',← he x hx hf,read_segment x hb₀ (hi.trans hl')]

end SDig

namespace SDig

theorem repair_many
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)

    {ι : Type} (b n L m fee : ι → ℕ)
    (I : Finset ι) (t a l : ℕ)
    (hb : ∀ i ∈ I, 2 ≤ b i)
    (hu : ∀ i ∈ I, (M (b i) (n i) (L i) t a).card ≤ m i)
    (hc : ∀ i ∈ I, m i = 0 ∨
      ((((m i*n i+1:ℕ):ℝ)*Real.logb 2 (b i))+3 ≤ fee i ∧
        (t:ℝ)+l ≤ L i*Real.logb 2 (b i)))
    (hfee : ∑ i ∈ I, fee i ≤ l) :
    ∃ y < 2^l, ∀ i ∈ I, M (b i) (n i) (L i) (t+l) (a*2^l+y) = ∅ := by
  classical
  induction I using Finset.induction_on generalizing t a l with
  | empty => exact ⟨0,by positivity, by simp⟩
  | @insert i I hi ih =>
    rw [sum_insert hi] at hfee
    have h₀ := mem_insert_self i I
    have h₁ (j : ι) (hj : j ∈ I) : j ∈ insert i I := mem_insert_of_mem hj
    have hle : (fee i:ℝ) ≤ l := by exact_mod_cast (show fee i ≤ l by omega)
    obtain ⟨v,hv,he⟩ := repair M hm (l := fee i) (hb i h₀) (hu i h₀)
      ((hc i h₀).imp_right fun h => ⟨h.1, (add_le_add_right hle _).trans h.2⟩)
    let d := l-fee i
    have hd : fee i+d = l := by unfold d; omega
    have hd' : t+fee i+d = t+l := by omega
    have ht : (↑(t+fee i):ℝ)+d = (t:ℝ)+l := by exact_mod_cast hd'
    obtain ⟨w,hw,hg⟩ := ih (t+fee i) (a*2^(fee i)+v) d
      (fun j hj => hb _ (h₁ j hj))
      (fun j hj => (card_le_card (missing_sub M hm _ _ _ _ _ _ _ hv)).trans
        (hu j (h₁ j hj)))
      (fun j hj => by rw [ht]; exact hc j (h₁ j hj)) (by unfold d; omega)
    have hp : 2^l = 2^(fee i)*2^d := by rw [← pow_add,hd]
    refine ⟨w+2^d*v,by rw [hp,mul_comm (2^fee i)]; exact (concat_split hw hv).1,?_⟩
    intro j hj
    rw [← hd',hp,show a*(2^fee i*2^d)+(w+2^d*v)=(a*2^fee i+v)*2^d+w by ring]
    rcases mem_insert.mp hj with rfl|h
    · exact subset_empty.mp (he ▸ missing_sub M hm (b j) (n j) (L j) _ d _ w hw)
    · exact hg _ h

end SDig

namespace SDig

/-- Cap the cost for each task at one. On a boundary child pay one and
elsewhere sum the weighted indicators of surviving tests. Hence a sum of
costs strictly below one is enough, even without simultaneous stability. -/
theorem capped_average {D : ℕ} (Bad I : Finset ℕ) (V : ℕ → Finset ℕ)
    (hv : ∀ y < D, V y ⊆ I) {z e w w' : ℝ}
    (hb : (Bad.card:ℝ) ≤ D*e)
    (hc : ∀ i ∈ I, (((range D).filter fun y => y ∉ Bad ∧ i ∈ V y).card:ℝ) ≤ D*z)
    (hw : 0 ≤ w') (hz : w'*z ≤ w) :
    (∑ y ∈ range D, min 1 (w'*(V y).card)) ≤ (D:ℝ)*(w*I.card+e) := by
  classical
  let A := (range D).filter (fun y => y ∈ Bad)
  have ha : A ⊆ Bad := fun _ h => (mem_filter.mp h).2
  have hi (y : ℕ) (hy : y ∈ range D) :
      min 1 (w'*(V y).card) ≤ (if y ∈ Bad then 1 else 0) +
        w' * (∑ i ∈ I, if y ∉ Bad ∧ i ∈ V y then 1 else 0) := by
    by_cases h : y ∈ Bad
    · simp [h]
    · rw [if_neg h,zero_add,sum_boole,show I.filter (fun i => y ∉ Bad ∧ i ∈ V y) = V y by
        ext i
        exact mem_filter.trans ⟨fun q => q.2.2,
          fun hi => ⟨hv _ (mem_range.mp hy) hi,h,hi⟩⟩]
      exact min_le_right _ _
  refine (sum_le_sum hi).trans ?_
  rw [sum_add_distrib,sum_boole,← mul_sum,sum_comm]
  simp_rw [sum_boole]
  refine le_trans (b := D*e + w' * (∑ _ ∈ I, D*z))
    (add_le_add ((Nat.cast_le.mpr (card_le_card ha)).trans hb)
      (mul_le_mul_of_nonneg_left (sum_le_sum hc) hw)) ?_
  rw [sum_const,nsmul_eq_mul]
  calc
    _ = D*(w'*z*I.card+e) := by ring
    _ ≤ _ := by gcongr

theorem weight_rule {R d g A ct : ℕ} (K : ℕ → ℝ) (rate : ℝ)
    (hd : d ≤ R) (hr : R ≤ 600) (hg : 36 ≤ g) (ha : 0 < A) :
    ∃ W : ℕ → ℝ, (∀ i, 0 ≤ W i) ∧
      W 0*ct ≤ 2*(ct:ℝ)*Real.exp (-(∑ i ∈ range d, K i)*rate)/A ∧
      1 ≤ W d*A ∧
      ∀ i, W (i+1)*((1+2/(2:ℝ)^g)*
        Real.exp (-(if i < d then K i else 0)*rate)) ≤ W i := by
  let e := 2/(2:ℝ)^g
  let u (i : ℕ) := (∑ j ∈ range d, K j) - ∑ j ∈ range (min i d), K j
  let Z (i : ℕ) := ((d:ℝ)-i)*e - u i*rate
  let W (i : ℕ) := Real.exp (Z i)/A
  have he : 0 ≤ e := by unfold e; positivity
  have hp : (0:ℝ)<A := by positivity
  refine ⟨W,fun i => by unfold W; positivity,?_,?_,?_⟩
  · have h₀ : e ≤ 1/1200 := by
      apply le_trans (b := 2/(2:ℝ)^36)
      · unfold e
        gcongr
        norm_num
      · norm_num
    have h₁ : (d:ℝ)*e ≤ 1/2 := by
      have h₂ : (d:ℝ) ≤ 600 := by exact_mod_cast hd.trans hr
      nlinarith
    have h₂ : Real.exp ((d:ℝ)*e) ≤ 2 :=
      (Real.exp_le_exp.mpr h₁).trans ((Real.exp_bound_div_one_sub_of_interval
        (by norm_num : (0:ℝ)≤1/2) (by norm_num)).trans (by norm_num))
    have hz : Z 0 = (d:ℝ)*e + -(∑ i ∈ range d, K i)*rate := by simp [Z,u,sub_eq_add_neg]
    unfold W
    rw [hz,Real.exp_add,div_mul_eq_mul_div,mul_right_comm]
    gcongr
  · unfold W
    rw [div_mul_cancel₀ _ hp.ne']
    simp [Z,u]
  · intro i
    let k := if i < d then K i else 0
    have hu : u i = u (i+1) + k := by
      by_cases h : i < d
      · simp only [u,min_eq_left h.le,min_eq_left (by omega : i+1 ≤ d),sum_range_succ,k,if_pos h]
        ring
      · have h' : d ≤ i := by omega
        simp [u,min_eq_right h',min_eq_right (by omega : d ≤ i+1),k,h]
    have hid : Z (i+1) + (e+ -k*rate) = Z i := by
      unfold Z
      rw [hu,Nat.cast_add,Nat.cast_one]
      ring
    have h₀ : (1+e) ≤ Real.exp e := by rw [add_comm]; exact Real.add_one_le_exp e
    change W (i+1)*((1+e)*Real.exp (-k*rate)) ≤ W i
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le)
      (show 0 ≤ W (i+1) by unfold W; positivity)).trans_eq ?_
    unfold W
    rw [div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add,hid]

end SDig

namespace SDig

set_option maxHeartbeats 900000 in
theorem potential
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L D g m d R B α : ℕ} {T F : ℕ → ℕ} {p k : ℝ}
    (hb : 2 ≤ b) (hn : 2 ≤ n) (hg : 36 ≤ g)
    (hr : R ≤ 600) (hd : d ≤ R) (hD : (D:ℝ) ≤ L*Real.logb 2 b)
    (hB : (M b n L (T 0) α).card ≤ B) (hp : 0 ≤ p)
    (hk : k ≤ ∑ i ∈ range d, ((fun i => ((min (D-T i) (F i) : ℕ)-2*(g:ℝ))/Real.logb 2 b-(n+1:ℝ)) i))
    (htest : B ≤ m ∨ ∃ s h : ℕ, 1 ≤ s ∧ 1 ≤ h ∧ h ≤ n ∧
      let J := (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)
      let A := b^(h-1)*(b-1)
      let rate := (s:ℝ)*A/((b:ℝ)^n*(A+s : ℝ))
      J ≤ m ∧ 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/((m+1-J)^s:ℕ) ≤ p)
    :
    ∃ C : ℕ → ℕ → ℕ → ℝ, (∀ i t a, 0 ≤ C i t a) ∧
      (∀ i t a l y, y < 2^l → C i (t+l) (a*2^l+y) ≤ C i t a) ∧
      C 0 (T 0) α ≤ p ∧
      (∀ i < R, ∀ a, (∑ y ∈ range (2^F i),
        min 1 (C (i+1) (T i+F i) (a*2^F i+y))) ≤
          (2:ℝ)^F i*(C i (T i) a+2/(2:ℝ)^g)) ∧
      (∀ t a, M b n L t a ⊆ M b n L (T 0) α →
        C d t a < 1 → (M b n L t a).card ≤ m) := by
  classical
  rcases htest with hm₀|⟨s,h,hs,hh,hu,hcrit⟩
  · refine ⟨fun _ _ _ => 0,fun _ _ _ => le_rfl,fun _ _ _ _ _ _ => le_rfl,hp,?_,?_⟩
    · intro i _ a
      simp only [min_eq_right (by norm_num : (0:ℝ)≤1),sum_const_zero]
      positivity
    · exact fun _ _ hsub _ => (card_le_card hsub).trans (hB.trans hm₀)
  let J := (2*s-1)*(∑ r ∈ Ico 1 h,b^r)+(s-1)
  let A := b^(h-1)*(b-1)
  let rate := (s:ℝ)*A/((b:ℝ)^n*(A+s : ℝ))
  let U := M b n L (T 0) α
  let K : ℕ → ℝ := fun i => ((min (D-T i) (F i) : ℕ)-2*(g:ℝ))/Real.logb 2 b-(n+1:ℝ)
  have hj : J ≤ m := hcrit.1
  have hc : 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/((m+1-J)^s:ℕ) ≤ p := hcrit.2
  have hpos : 0 < (m+1-J)^s := pow_pos (by omega) _
  obtain ⟨ct,H,hct,hgood,hlarge⟩ := tuple_tests hb hu hs U
    (fun w hw => missing_bound M hm hw) hB rfl hj
  obtain ⟨W,hw,hw₀,hwd,hstep⟩ := weight_rule (ct := ct) K rate hd hr hg hpos
  let S (t a : ℕ) := (range ct).filter (fun z => H z ⊆ M b n L t a)
  have hsub (t a l y : ℕ) (hy : y < 2^l) : S (t+l) (a*2^l+y) ⊆ S t a := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,hz'.trans (missing_sub M hm _ _ _ _ _ _ _ hy)⟩
  refine ⟨fun i t a => W i * (S t a).card,fun i t a =>
    mul_nonneg (hw i) (by positivity),?_,?_,?_,?_⟩
  · intro i t a l y hy
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card (hsub t a l y hy))) (hw i)
  · have h₀ : (S (T 0) α).card ≤ ct := (card_filter_le _ _).trans_eq (card_range _)
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₀) (hw 0)).trans
      (hw₀.trans (le_trans ?_ hc))
    have hr₀ : 0 ≤ rate := by unfold rate; positivity
    change k ≤ ∑ i ∈ range d, K i at hk
    gcongr
  · intro i _ a
    let k' := if i < d then K i else 0
    have hh' : k' ≤ 0 ∨ k' ≤ K i := by
      unfold k'
      split <;> simp
    obtain ⟨Bad,hbad,hprob⟩ := sample M hm (t := T i) (l := F i) (a := a) (g := g)
      hb (by omega : 1 ≤ n) hD hh'
    let V (y : ℕ) := S (T i+F i) (a*2^F i+y)
    let z := (1+2/(2:ℝ)^g)*Real.exp (-k'*rate)
    have hcount (q : ℕ) (hq : q ∈ S (T i) a) :
        (((range (2^F i)).filter fun y => y ∉ Bad ∧ q ∈ V y).card:ℝ) ≤
          ((2^F i:ℕ):ℝ)*z := by
      have hq' := (mem_filter.mp hq).1
      obtain ⟨hs',he,hov⟩ := hgood q (mem_range.mp hq')
      have hs₁ := hprob (H q) h hh hu (fun _ h => missing_bound M hm (hs' h)) hov
      simp only [V,S,mem_filter,hq',true_and,Nat.cast_pow,Nat.cast_ofNat]
      rw [he] at hs₁
      exact hs₁
    have hbad' : (Bad.card:ℝ) ≤ ((2^F i:ℕ):ℝ)*(2/(2:ℝ)^g) := by
      push_cast; exact hbad
    have hz := capped_average Bad (S (T i) a) V (fun _ => hsub _ _ _ _)
      hbad' hcount (hw (i+1)) (hstep i)
    rw [Nat.cast_pow,Nat.cast_ofNat] at hz
    exact hz
  · intro t a hU hsmall
    by_contra! hbig
    have he : (m+1-J)^s ≤ (S t a).card := hlarge _ hU hbig
    exact hsmall.not_ge (hwd.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (hw d)))

end SDig

namespace SDig

theorem choose_child {ι : Type} (I : Finset ι) {l i R : ℕ}
    (X : ι → ℕ → ℝ) (Y E : ι → ℝ) (hi : i < R)
    (hX : ∀ j ∈ I, ∀ y, 0 ≤ X j y) (he : ∀ j ∈ I, 0 ≤ E j)
    (havg : ∀ j ∈ I, (∑ y ∈ range (2^l), min 1 (X j y)) ≤ (2:ℝ)^l*(Y j+E j))
    (hcurr : (∑ j ∈ I, Y j) + ((R-i:ℕ):ℝ)*(∑ j ∈ I, E j) < 1) :
    ∃ y < 2^l, (∑ j ∈ I, X j y) + ((R-(i+1):ℕ):ℝ)*(∑ j ∈ I, E j) < 1 := by
  let V (j : ι) (y : ℕ) := min 1 (X j y)
  let e := ∑ j ∈ I, E j
  let c := ((R-(i+1):ℕ):ℝ)*e
  have hc : 0 ≤ c := mul_nonneg (by positivity) (sum_nonneg he)
  have hs : (∑ j ∈ I, Y j) + e < 1 - c := by
    change (∑ j ∈ I, Y j) + ((R-i:ℕ):ℝ)*e < 1 at hcurr
    rw [show R-i=R-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one] at hcurr
    unfold c
    linarith
  have ht : (∑ y ∈ range (2^l), ∑ j ∈ I, V j y) <
      ∑ _ ∈ range (2^l), (1-c) := by
    rw [sum_comm,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
    refine (sum_le_sum havg).trans_lt ?_
    rw [← mul_sum,sum_add_distrib]
    exact mul_lt_mul_of_pos_left hs (by positivity)
  obtain ⟨y,hy,hg⟩ := exists_lt_of_sum_lt ht
  have heq (j : ι) (hj : j ∈ I) : X j y = V j y := by
    have h₀ : V j y ≤ ∑ k ∈ I, V k y :=
      single_le_sum (f := fun k => V k y)
        (fun k hk => le_min zero_le_one (hX _ hk _)) hj
    have h₁ : V j y < 1 := by linarith
    have h₂ : X j y < 1 := (min_lt_iff.mp h₁).resolve_left (lt_irrefl _)
    exact (min_eq_right h₂.le).symm
  refine ⟨y,mem_range.mp hy,?_⟩
  rw [sum_congr rfl heq]
  exact lt_sub_iff_add_lt.mp hg

theorem append_child {t a l y : ℕ} (ha : a < 2^t) (hy : y < 2^l) :
    a*2^l+y < 2^(t+l) := by
  rw [add_comm,mul_comm a,pow_add,mul_comm (2^t)]
  exact (concat_split hy ha).1

end SDig

namespace SDig

set_option maxHeartbeats 900000 in
theorem compose
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {ι : Type} (I : Finset ι) (b n L m d fee : ι → ℕ)
    (p E : ι → ℝ) (T F G : ℕ → ℕ) (R α : ℕ) (C : ι → ℕ → ℕ → ℕ → ℝ)
    (hT : ∀ i < R, T i+F i+G i = T (i+1))
    (hα : α < 2^T 0)
    (hb : ∀ j ∈ I, 2 ≤ b j)
    (hd : ∀ j ∈ I, 1 ≤ d j ∧ d j ≤ R)
    (hc : ∀ j ∈ I, m j = 0 ∨
      ((((m j*n j+1:ℕ):ℝ)*Real.logb 2 (b j))+3 ≤ fee j ∧
        (T (d j):ℝ) ≤ L j*Real.logb 2 (b j)))
    (hfee : ∀ i < R, ∑ j ∈ I with d j = i+1, fee j ≤ G i)
    (he : ∀ j ∈ I, 0 ≤ E j)
    (htotal : (∑ j ∈ I,p j) + R*(∑ j ∈ I,E j) < 1)
    (hnn : ∀ j ∈ I, ∀ i t a, 0 ≤ C j i t a)
    (hmono : ∀ j ∈ I, ∀ i t a l y, y < 2^l → C j i (t+l) (a*2^l+y) ≤ C j i t a)
    (hstart : ∀ j ∈ I, C j 0 (T 0) α ≤ p j)
    (havg : ∀ j ∈ I, ∀ i < R, ∀ a, (∑ y ∈ range (2^F i),
        min 1 (C j (i+1) (T i+F i) (a*2^F i+y))) ≤
          (2:ℝ)^F i*(C j i (T i) a+E j))
    (hfinal : ∀ j ∈ I, ∀ t a, M (b j) (n j) (L j) t a ⊆ M (b j) (n j) (L j) (T 0) α →
        C j (d j) t a < 1 → (M (b j) (n j) (L j) t a).card ≤ m j)
    :
    ∃ a < 2^T R, ∀ j ∈ I, M (b j) (n j) (L j) (T R) a = ∅ := by
  classical
  have main_ind (i : ℕ) (hi : i ≤ R) :
      ∃ a < 2^T i,
        (∀ j ∈ I, M (b j) (n j) (L j) (T i) a ⊆ M (b j) (n j) (L j) (T 0) α) ∧
        (∀ j ∈ I, d j ≤ i → M (b j) (n j) (L j) (T i) a = ∅) ∧
        (∑ j ∈ I, C j i (T i) a) + ((R-i:ℕ):ℝ)*(∑ j ∈ I,E j) < 1 := by
    induction i with
    | zero =>
      refine ⟨α,hα,fun _ _ => Subset.rfl,?_,?_⟩
      · intro j hj h
        have := (hd j hj).1
        omega
      · rw [Nat.sub_zero]
        exact lt_of_le_of_lt (add_le_add_left (sum_le_sum hstart) _) htotal
    | succ i ih =>
      obtain ⟨a,ha,hsub,hprev,hs⟩ := ih (by omega)
      obtain ⟨y,hy,hg⟩ := choose_child I (l := F i) (i := i) (R := R)
        (fun j y => C j (i+1) (T i+F i) (a*2^F i+y)) (fun j => C j i (T i) a) E
        hi (fun _ hj _ => hnn _ hj _ _ _) he (fun j hj => havg j hj i hi a) hs
      let t := T i+F i
      let u := a*2^F i+y
      let J := I.filter fun j => d j = i+1
      have hincl (j : ι) (hj : j ∈ I) :
          M (b j) (n j) (L j) t u ⊆ M (b j) (n j) (L j) (T 0) α :=
        (missing_sub M hm _ _ _ _ _ _ _ hy).trans (hsub _ hj)
      have ht : (∑ j ∈ I, C j (i+1) t u) < 1 := lt_of_le_of_lt
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg he))) hg
      have hu (j : ι) (hj : j ∈ J) : (M (b j) (n j) (L j) t u).card ≤ m j := by
        obtain ⟨hj',heq⟩ := mem_filter.mp hj
        apply hfinal j hj' _ _ (hincl _ hj')
        rw [heq]
        exact (single_le_sum (f := fun z => C z (i+1) t u)
          (fun z hz => hnn z hz _ _ _) hj').trans_lt ht
      obtain ⟨z,hz,hdone⟩ := repair_many M hm b n L m fee J t u (G i)
        (fun j hj => hb j (mem_filter.mp hj).1) hu (fun j hj => by
          obtain ⟨hj',heq⟩ := mem_filter.mp hj
          have hf := hc j hj'
          rw [heq,← hT i hi,Nat.cast_add (T i+F i) (G i)] at hf
          exact hf) (hfee i hi)
      have h₀ : T (i+1) = t + G i := (hT i hi).symm
      rw [h₀]
      refine ⟨u*2^G i+z, append_child (append_child ha hy) hz,?_,?_,?_⟩
      · intro j hj
        exact (missing_sub M hm _ _ _ _ _ _ _ hz).trans (hincl _ hj)
      · intro j hj hle
        rcases lt_or_eq_of_le hle with hlt|heq
        · have h₁ := hprev j hj (by omega)
          have h₂ := (missing_sub M hm (b j) (n j) (L j) t (G i) u z hz).trans
            (missing_sub M hm _ _ _ _ _ _ _ hy)
          rw [h₁] at h₂
          exact subset_empty.mp h₂
        exact hdone j (mem_filter.mpr ⟨hj,heq⟩)
      · refine lt_of_le_of_lt (add_le_add_left (sum_le_sum ?_) _) hg
        exact fun j hj => hmono j hj (i+1) t u (G i) z hz
  obtain ⟨a,ha,-,he,-⟩ := main_ind R le_rfl
  exact ⟨a,ha,fun j hj => he j hj (hd j hj).2⟩

end SDig

namespace SDig

theorem schedule
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {ι : Type} (I : Finset ι) (b n L m d fee : ι → ℕ)
    (p : ι → ℝ) (T F G : ℕ → ℕ) (R α : ℕ)
    (hr : R ≤ 600)
    (hT : ∀ i < R, T i+F i+G i = T (i+1))
    (hα : α < 2^T 0)
    (hfee : ∀ i < R, ∑ j ∈ I with d j = i+1, fee j ≤ G i)
    (htotal : (∑ j ∈ I,p j) + R*(∑ j ∈ I,2/(2:ℝ)^(b j+n j+32)) < 1)
    (hjob : (∀ j ∈ I, 2 ≤ b j ∧ 2 ≤ n j ∧ 1 ≤ d j ∧ d j ≤ R ∧ 0 ≤ p j ∧
      ((m j) = 0 ∨ (((((m j)*(n j)+1:ℕ):ℝ)*Real.logb 2 (b j))+3 ≤ (fee j) ∧
      (T (d j):ℝ) ≤ (L j)*Real.logb 2 (b j))) ∧
      ∃ (B D : ℕ) (k : ℝ), (M (b j) (n j) (L j) (T 0) α).card ≤ B ∧
      (D:ℝ) ≤ (L j)*Real.logb 2 (b j) ∧
      k ≤ (∑ i ∈ range (d j), (((min (D-T i) (F i) : ℕ)-2*((b j+n j+32:ℕ):ℝ))/Real.logb 2 (b j)-((n j)+1:ℝ))) ∧
      (B ≤ (m j) ∨ ∃ s h : ℕ, 1 ≤ s ∧ 1 ≤ h ∧ h ≤ (n j) ∧
      let J := (2*s-1)*(∑ r ∈ Ico 1 h, (b j)^r)+(s-1)
      let A := (b j)^(h-1)*((b j)-1)
      let rate := (s:ℝ)*A/(((b j):ℝ)^(n j)*(A+s : ℝ))
      J ≤ (m j) ∧ 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/(((m j)+1-J)^s:ℕ) ≤ (p j)))) :
    ∃ a < 2^T R, ∀ j ∈ I, M (b j) (n j) (L j) (T R) a = ∅ := by
  classical
  have he (j : ι) (hj : j ∈ I) :
    ∃ C : ℕ → ℕ → ℕ → ℝ, (∀ i t a, 0 ≤ C i t a) ∧
      (∀ i t a l y, y < 2^l → C i (t+l) (a*2^l+y) ≤ C i t a) ∧
      C 0 (T 0) α ≤ (p j) ∧
      (∀ i < R, ∀ a, (∑ y ∈ range (2^F i),
        min 1 (C (i+1) (T i+F i) (a*2^F i+y))) ≤
          (2:ℝ)^F i*(C i (T i) a+2/(2:ℝ)^(b j+n j+32))) ∧
      (∀ t a, M (b j) (n j) (L j) t a ⊆ M (b j) (n j) (L j) (T 0) α →
        C (d j) t a < 1 → (M (b j) (n j) (L j) t a).card ≤ (m j)) := by
    obtain ⟨hb,hn,-,hd,hp,-,B,D,k,hB,hD,hk,ht⟩ := hjob j hj
    exact potential M hm hb hn (by omega) hr hd hD hB hp hk ht
  choose! C hnn hmono hstart havg hfinal using he
  refine compose M hm I b n L m d fee p (fun j => 2/(2:ℝ)^(b j+n j+32)) T F G R α C
    hT hα (fun j hj => (hjob j hj).1) ?_ ?_ hfee (fun j _ => by positivity)
    htotal hnn hmono hstart havg hfinal
  · intro j hj
    obtain ⟨-,-,h,h',-⟩ := hjob j hj
    exact ⟨h,h'⟩
  · intro j hj
    exact (hjob j hj).2.2.2.2.2.1

end SDig

namespace SDig

/- To take limits, permit either interval at its endpoints. A cover in
all lengths then automatically avoids all ambiguities. -/
theorem closed_requirement (b n L : ℕ) :
    IsClosed {x : ℝ | ∀ w < b^n, ∃ j : ℕ, j+n ≤ L ∧ ∃ q : ℕ,
      q ≤ b^(j+n) ∧ q%b^n = w ∧
      (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1} := by
  have heq : {x : ℝ | ∀ w < b^n, ∃ j : ℕ, j+n ≤ L ∧ ∃ q : ℕ,
      q ≤ b^(j+n) ∧ q%b^n = w ∧
      (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1} =
      ⋂ w ∈ range (b^n), ⋃ j ∈ (range (L+1)).filter (fun j => j+n ≤ L),
        ⋃ q ∈ (range (b^(j+n)+1)).filter (fun q => q%b^n = w),
          {x : ℝ | (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_iUnion,mem_filter,mem_range,
      Nat.lt_succ_iff,exists_prop]
    constructor
    · intro h w hw
      obtain ⟨j,hj,q,hq,he,hl,hr⟩ := h w hw
      exact ⟨j,⟨by omega,hj⟩,q,⟨hq,he⟩,hl,hr⟩
    · intro h w hw
      obtain ⟨j,⟨-,hj⟩,q,⟨hq,he⟩,hl,hr⟩ := h w hw
      exact ⟨j,hj,q,hq,he,hl,hr⟩
  rw [heq]
  refine isClosed_biInter fun w _ => isClosed_biUnion_finset fun j _ =>
    isClosed_biUnion_finset fun q _ => ?_
  exact (isClosed_le continuous_const (continuous_id.mul continuous_const)).inter
    (isClosed_le (continuous_id.mul continuous_const) continuous_const)

theorem weaken {x : ℝ} (hx : x ∈ Set.Ico (0:ℝ) 1) {b n L : ℕ}
    (h : ∀ w < b^n, ∃ j : ℕ, j+n ≤ L ∧ ⌊x*(b:ℝ)^(j+n)⌋₊%b^n = w) :
    ∀ w < b^n, ∃ j : ℕ, j+n ≤ L ∧ ∃ q : ℕ,
      q ≤ b^(j+n) ∧ q%b^n = w ∧
      (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1 := by
  have hx' := hx.1
  intro w hw
  obtain ⟨j,hj,he⟩ := h w hw
  refine ⟨j,hj,⌊x*(b:ℝ)^(j+n)⌋₊,?_,he,Nat.floor_le (by positivity), (Nat.lt_floor_add_one _).le⟩
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow]
  exact mul_le_of_le_one_left (by positivity) hx.2.le

theorem encode {b : ℕ} {n : ℕ} (w : Fin n → Fin b) :
    ∃ q < b^n, ∀ i : Fin n, q / b^(n-(i.val+1)) % b = (w i).val := by
  induction n with
  | zero => exact ⟨0,by simp,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih fun i => w i.castSucc
    let z := (w (Fin.last n)).val
    have hv := concat_split (w (Fin.last n)).isLt hu
    refine ⟨z+b*u,by rw [pow_succ']; exact hv.1,?_⟩
    intro i
    by_cases hh : i.val = n
    · have hi : i = Fin.last n := Fin.ext hh
      rw [hi, Fin.val_last, Nat.sub_self,pow_zero,Nat.div_one]
      exact hv.2.1
    · have hl : i.val < n := by omega
      let a : Fin n := ⟨i.val,hl⟩
      have hi : a.castSucc = i := Fin.ext rfl
      have h₀ : n+1-(i.val+1) = 1+(n-(a.val+1)) := by change n+1-(i.val+1) = 1+(n-(i.val+1)); omega
      rw [h₀,← read_shift,pow_one]
      change ((w (Fin.last n)).val+b*u)/b/b^(n-(a.val+1))%b = _
      rw [hv.2.2,he a,hi]

theorem digits_from_code {b : ℕ} [NeZero b] {n j : ℕ} {x : ℝ}
    (w : Fin n → Fin b) {q : ℕ} (he : ∀ i : Fin n, q / b^(n-(i.val+1)) % b = (w i).val)
    (hq : ⌊x*(b:ℝ)^(j+n)⌋₊%b^n = q) :
    ∀ i : Fin n, Real.digits x b (j+i.val) = w i := by
  intro i
  apply Fin.ext
  change ⌊x*(b:ℝ)^(j+i.val+1)⌋₊%b = _
  rw [← he i,← hq]
  have hr := read_low (b := b) (n := 1) (i := n-(i.val+1)) (m := n)
    (by omega) ⌊x*(b:ℝ)^(j+n)⌋₊
  rw [pow_one] at hr
  have h := floor_drop x (NeZero.pos b) (n-(i.val+1)) (j+i.val+1)
  rw [show j+i.val+1+(n-(i.val+1))=j+n by omega] at h
  rw [hr,h]

theorem no_endpoint {x : ℝ} {b : ℕ} (hb : 2 ≤ b) (L : ℕ → ℕ)
    (hc : ∀ n, 2 ≤ n → ∀ w < b^n, ∃ j : ℕ, j+n ≤ (L n) ∧ ∃ q : ℕ,
      q ≤ b^(j+n) ∧ q%b^n = w ∧
      (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1)
    (p m : ℕ) : x*(b:ℝ)^p ≠ m := by
  intro heq
  have hb' : 1 < b := hb
  have hw : 1 < b^(p+2) := one_lt_pow₀ hb' (by omega)
  obtain ⟨j,-,q,-,hq,hl,hr⟩ := hc (p+2) (by omega) 1 hw
  have he : x*(b:ℝ)^(j+(p+2)) = ((m*b^j*b^2:ℕ):ℝ) := by
    rw [show j+(p+2)=p+j+2 by omega,pow_add,pow_add,← mul_assoc,← mul_assoc,heq]
    push_cast
    rfl
  rw [he] at hl hr
  have hl' : q ≤ m*b^j*b^2 := by exact_mod_cast hl
  have hr' : m*b^j*b^2 ≤ q+1 := by exact_mod_cast hr
  have hd : q%b^2 = 1 := by
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow b (by omega : 2 ≤ p+2)),hq,
      Nat.mod_eq_of_lt (one_lt_pow₀ hb' (by omega))]
  have hh := Nat.mod_add_div q (b^2)
  rw [hd] at hh
  have hb₂ : 2 < b^2 := by nlinarith
  by_cases hlo : m*b^j ≤ q/b^2
  · have hv := Nat.mul_le_mul_left (b^2) hlo
    rw [mul_comm (b^2) (m*b^j)] at hv
    omega
  · have hv := Nat.mul_le_mul_left (b^2) (show q/b^2+1 ≤ m*b^j by omega)
    rw [mul_comm (b^2) (m*b^j),Nat.mul_add,mul_one] at hv
    omega

theorem exact_digits {x : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : 2 ≤ b) (L : ℕ → ℕ)
    (hc : ∀ n, 2 ≤ n → ∀ w < b^n, ∃ j : ℕ, j+n ≤ (L n) ∧ ∃ q : ℕ,
      q ≤ b^(j+n) ∧ q%b^n = w ∧
      (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1) :
    ∀ n, 2 ≤ n → ∀ w < b^n, ∃ j : ℕ, j+n ≤ (L n) ∧ ⌊x*(b:ℝ)^(j+n)⌋₊%b^n = w := by
  intro n hn w hw
  obtain ⟨j,hj,q,-,hq,hl,hr⟩ := hc n hn _ hw
  have ht : x*(b:ℝ)^(j+n)<(q:ℝ)+1 := lt_of_le_of_ne hr (by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_add]; exact no_endpoint hb L hc _ _)
  refine ⟨j,hj,?_⟩
  rw [(Nat.floor_eq_iff (by positivity)).mpr ⟨hl,ht⟩,hq]

end SDig

namespace SDig

theorem from_cell
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {t a : ℕ} (ha : a < 2^t) :
    ∃ x : ℝ, x ∈ Set.Ico 0 1 ∧ ∀ b n L, M b n L t a = ∅ →
      ∀ w < b^n, ∃ j : ℕ, j+n ≤ L ∧ ⌊x*(b:ℝ)^(j+n)⌋₊%b^n = w := by
  let x := (a:ℝ)/2^t
  have h : (a:ℝ) < 2^t := by exact_mod_cast ha
  have hx : 0 ≤ x := by unfold x; positivity
  have h₀ : x < 1 := (div_lt_one (by positivity)).mpr h
  have hf : ⌊x*2^t⌋₊ = a := by
    unfold x
    rw [div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]
  refine ⟨x,⟨hx,h₀⟩,?_⟩
  intro b n L he w hw
  by_contra! h
  have hm' := (hm b n L t a w).mpr ⟨hw,x,hx,hf,h⟩
  rw [he] at hm'
  exact notMem_empty _ hm'

theorem simultaneous
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    (L : ℕ → ℕ → ℕ)
    (hall : ∀ I : Finset (ℕ × ℕ), (∀ j ∈ I, 2 ≤ j.1 ∧ 2 ≤ j.2) →
      ∃ t a : ℕ, a < 2^t ∧ ∀ j ∈ I, M j.1 j.2 (L j.1 j.2) t a = ∅) :
    ∃ x : ℝ, x ∈ Set.Ico 0 1 ∧
      ∀ (b : ℕ) [NeZero b], 2 ≤ b → ∀ n : ℕ, 2 ≤ n → ∀ w : Fin n → Fin b,
        ∃ j : ℕ, j+n ≤ L b n ∧ ∀ i : Fin n, Real.digits x b (j+i.val) = w i := by
  classical
  let Z (v : ℕ × ℕ) := {x : ℝ | 2 ≤ v.1 ∧ 2 ≤ v.2 →
    ∀ w < v.1^v.2, ∃ j : ℕ, j+v.2 ≤ L v.1 v.2 ∧ ∃ q : ℕ,
      q ≤ v.1^(j+v.2) ∧ q%v.1^v.2 = w ∧
      (q:ℝ) ≤ x*(v.1:ℝ)^(j+v.2) ∧ x*(v.1:ℝ)^(j+v.2) ≤ (q:ℝ)+1}
  have hclosed (v : ℕ × ℕ) : IsClosed (Z v) := by
    by_cases h : 2 ≤ v.1 ∧ 2 ≤ v.2
    · simpa only [Z,h,true_and,true_implies] using closed_requirement v.1 v.2 (L v.1 v.2)
    · have he : Z v = Set.univ := Set.eq_univ_of_forall fun _ hv => (h hv).elim
      rw [he]; exact isClosed_univ
  have hfinite (I : Finset (ℕ × ℕ)) :
      ((Set.Icc (0:ℝ) 1) ∩ ⋂ v ∈ I, Z v).Nonempty := by
    obtain ⟨t,a,ha,hcov⟩ := hall (I.filter (fun j => 2 ≤ j.1 ∧ 2 ≤ j.2))
      (fun _ h => (mem_filter.mp h).2)
    obtain ⟨x,hx,hg⟩ := from_cell M hm ha
    refine ⟨x,⟨hx.1,hx.2.le⟩,Set.mem_iInter₂.mpr ?_⟩
    intro v hv h
    exact weaken hx (hg _ _ _ (hcov v (mem_filter.mpr ⟨hv,h⟩)))
  obtain ⟨x,hx,hz⟩ := isCompact_Icc.inter_iInter_nonempty Z hclosed hfinite
  have hall' (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 2 ≤ n) :
      ∀ w < b^n, ∃ j : ℕ, j+n ≤ L b n ∧ ∃ q : ℕ,
      q ≤ b^(j+n) ∧ q%b^n = w ∧
      (q:ℝ) ≤ x*(b:ℝ)^(j+n) ∧ x*(b:ℝ)^(j+n) ≤ (q:ℝ)+1 :=
    (Set.mem_iInter.mp hz (b,n)) ⟨hb,hn⟩
  have hlt : x < 1 := lt_of_le_of_ne hx.2 (by
    simpa only [pow_zero,mul_one,Nat.cast_one] using
      no_endpoint (by decide : 2 ≤ (2:ℕ)) (L 2) (hall' 2 le_rfl) 0 1)
  refine ⟨x,⟨hx.1,hlt⟩,?_⟩
  intro b _ hb n hn w
  obtain ⟨q,hq,he⟩ := encode w
  obtain ⟨j,hj,hw⟩ := exact_digits hx.1 hb (L b) (hall' b hb) n hn q hq
  exact ⟨j,hj,digits_from_code w he hw⟩

end SDig

namespace SDig

/-- A tangent line to the exponential at 40 log 2 suffices for all sizes
from 2^40 onwards. The two numerical comparisons are integer powers. -/
theorem endpoint_lb : (29:ℝ)/25 ≤ c₀ := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<4^29)
    (by norm_num : (4:ℝ)^29 ≤ 5^25)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [c₀,le_div_iff₀ (Real.log_pos (by norm_num))]
  linarith

theorem tangent {N : ℝ} (hn : (2:ℝ)^40 ≤ N) :
    3 * Real.log N * N ≤ N ^ c₀ := by
  have hp : 0 < N := by linarith
  have hx := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at hx
  norm_num only [Nat.cast_ofNat] at hx
  have h₀ := Real.log_le_log (by positivity : (0:ℝ)<84^5)
    (by norm_num : (84:ℝ)^5 ≤ 2^32)
  rw [Real.log_pow,Real.log_pow] at h₀
  norm_num only [Nat.cast_ofNat] at h₀
  let u := 32/5 * Real.log 2
  let v := (Real.log N - 40*Real.log 2)*(4/25)
  have hu : 84 ≤ Real.exp u := by
    calc
      (84:ℝ) = Real.exp (Real.log 84) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by unfold u; linarith)
  have hv : 3*Real.log N ≤ 84*(v+1) := by
    unfold v
    linarith [Real.log_two_lt_d9]
  have hw : 0 ≤ v+1 := by unfold v; linarith
  have he : 3*Real.log N ≤ Real.exp (Real.log N*(4/25)) := by
    rw [show Real.log N*(4/25)=u+v by unfold u v; ring,Real.exp_add]
    exact hv.trans (mul_le_mul hu (Real.add_one_le_exp _) hw (Real.exp_pos _).le)
  calc
    _ ≤ Real.exp (Real.log N*(4/25))*N := mul_le_mul_of_nonneg_right he hp.le
    _ = N^((29:ℝ)/25) := by
      rw [show (29:ℝ)/25=4/25+1 by norm_num,Real.rpow_add hp,Real.rpow_one,
        Real.rpow_def_of_pos hp]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) endpoint_lb

theorem tail_exp {N β : ℝ} (hn : (2:ℝ)^40 ≤ N) (hb : 2 ≤ β) :
    2*N*Real.exp (-(4/5*N^c₀)*((β-1)/(N*β))) ≤
      if β < 8 then 2*Real.exp (-(Real.log N)/5) else 2/N := by
  have hp : 0 < N := by linarith
  have hb' : 0 < β := by linarith
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have h := tangent hn
  let z := -(4/5*N^c₀)*((β-1)/(N*β))
  have hz : z ≤ -(4/5*(3*Real.log N*N))*((β-1)/(N*β)) := by
    have h' : 0 ≤ (β-1)/(N*β) := div_nonneg (by linarith) (by positivity)
    unfold z
    gcongr
  have he : 2*N*Real.exp z = 2*Real.exp (Real.log N + z) := by
    rw [Real.exp_add,Real.exp_log hp,mul_assoc]
  rw [he]
  split
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    refine le_trans (add_le_add_right hz _) ?_
    field_simp
    nlinarith [mul_nonneg (mul_nonneg hp.le hl) (show 0 ≤ β-2 by linarith)]
  · rename_i hβ
    have hb₀ : 8 ≤ β := by linarith
    calc
      _ ≤ 2*Real.exp (-Real.log N) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        refine le_trans (add_le_add_right hz _) ?_
        field_simp
        nlinarith [mul_nonneg (mul_nonneg hp.le hl) (show 0 ≤ β-6 by linarith)]
      _ = _ := by rw [Real.exp_neg,Real.exp_log hp,div_eq_mul_inv]

end SDig

namespace SDig

theorem available_bits {T F G : ℕ → ℕ} {R D : ℕ}
    (hT : ∀ i < R, T i+F i+G i = T (i+1))
    (hF : ∀ i < R, 43*G i ≤ 7*F i) (hd : D ≤ T R) :
    43*D ≤ 43*T 0 + 50*∑ i ∈ range R, min (D-T i) (F i) := by
  have h (r : ℕ) (hr : r ≤ R) :
      43*min D (T r) ≤ 43*T 0 + 50*∑ i ∈ range r, min (D-T i) (F i) := by
    induction r with
    | zero => simp
    | succ i ih =>
      have ht := hT i hr
      have hf := hF i hr
      have hh := ih (by omega)
      rw [sum_range_succ]
      omega
  simpa only [min_eq_left hd] using h R le_rfl

theorem sq_le_two_pow (n : ℕ) : n^2 ≤ 4*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ (2:ℕ)]
    by_cases h : n < 3
    · interval_cases n <;> norm_num
    nlinarith

theorem tail_overhead {b n R : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n)
    (hN : 2^40 ≤ b^n) (hr : R ≤ 600) :
    R*(2*(b+n+32)+(n+1)) ≤ b^n / 100 := by
  have hb' : b^2 ≤ b^n := Nat.pow_le_pow_right (by omega) hn
  have hn' := (sq_le_two_pow n).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hb n))
  have h₁ : 1000000*b ≤ b^n := by
    rcases le_total b 1000000 with h|h
    · omega
    · nlinarith
  have h₂ : 500000*n ≤ b^n := by
    rcases le_total n 2000000 with h|h
    · omega
    · nlinarith
  have h₃ := Nat.mul_le_mul_right (2*(b+n+32)+(n+1)) hr
  omega

theorem count_starts {U D S n R g : ℕ} {E Z N : ℝ}
    (hE : 1 ≤ E) (hN : 2^40 ≤ N) (hZ : N ≤ Z)
    (hS : S ≤ 33554432) (hD : (Z-1)*E-1 ≤ D)
    (hU : 43*D ≤ 43*S+50*U)
    (hO : ((R*(2*g+(n+1)):ℕ):ℝ) ≤ N/100) :
    4/5*Z ≤ ((U:ℝ)-R*(2*g))/E-R*(n+1:ℝ) := by
  have hE' : 0 < E := by linarith
  have hs : (S:ℝ) ≤ 33554432 := by exact_mod_cast hS
  have hu : 43*(D:ℝ) ≤ 43*S+50*U := by exact_mod_cast hU
  push_cast at hO
  rw [le_sub_iff_add_le,le_div_iff₀ hE']
  have ho₁ : (R:ℝ)*(2*g) ≤ R*(2*g)*E :=
    le_mul_of_one_le_right (by positivity) hE
  have ho₂ := mul_le_mul_of_nonneg_right hO hE'.le
  have hs' : (S:ℝ) ≤ (S:ℝ)*E := le_mul_of_one_le_right (by positivity) hE
  have h₀ : (S:ℝ)+2+N/100 ≤ (6/100)*Z := by linarith
  linarith [mul_le_mul_of_nonneg_right h₀ hE'.le]

theorem starts_identity (b n g d D : ℕ) (T F : ℕ → ℕ) :
    (∑ i ∈ range d, (((min (D-T i) (F i) : ℕ)-2*(g:ℝ))/Real.logb 2 b-(n+1:ℝ))) =
      ((↑(∑ i ∈ range d, min (D-T i) (F i)):ℝ)-d*(2*(g:ℝ)))/Real.logb 2 b-d*(n+1:ℝ) := by
  rw [sum_sub_distrib,← sum_div,sum_sub_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_sum]

theorem tail_starts {b n L D R : ℕ} {T F G : ℕ → ℕ}
    (hb : 2 ≤ b) (hn : 2 ≤ n) (hN : 2^40 ≤ b^n)
    (hL : L = ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊) (hD : D = ⌊(L:ℝ)*Real.logb 2 b⌋₊)
    (hr : R ≤ 600) (hS : T 0 ≤ 33554432)
    (hT : ∀ i < R, T i+F i+G i = T (i+1))
    (hF : ∀ i < R, 43*G i ≤ 7*F i) (hd : D ≤ T R) :
    4/5*((b:ℝ)^n)^c₀ ≤ ∑ i ∈ range R,
      (((min (D-T i) (F i) : ℕ)-2*((b+n+32:ℕ):ℝ))/Real.logb 2 b-(n+1:ℝ)) := by
  have hE := bits_ge hb
  have hn' : (2:ℝ)^40 ≤ (b:ℝ)^n := by exact_mod_cast hN
  have hz : (b:ℝ)^n ≤ ((b:ℝ)^n)^c₀ := by
    apply Real.self_le_rpow_of_one_le (by linarith)
    linarith [endpoint_lb]
  rw [starts_identity]
  refine count_starts hE hn' hz hS ?_ (available_bits hT hF hd) ?_
  · rw [Real.rpow_natCast_mul (by positivity)] at hL
    have h₁ := Nat.lt_floor_add_one (((b:ℝ)^n)^c₀)
    rw [← hL] at h₁
    have h₂ := Nat.lt_floor_add_one ((L:ℝ)*Real.logb 2 b)
    rw [← hD] at h₂
    nlinarith
  · have hh := tail_overhead hb hn hN hr
    have h := (Nat.le_div_iff_mul_le (by decide : 0<(100:ℕ))).mp hh
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast h

end SDig

namespace SDig

theorem missing_card
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    (b n L t a : ℕ) : (M b n L t a).card ≤ b^n := by
  have h : M b n L t a ⊆ range (b^n) := fun _ hw => mem_range.mpr (missing_bound M hm hw)
  exact (card_le_card h).trans_eq (card_range _)

theorem tail_singleton {b n : ℕ} (hb : 2 ≤ b) (hN : 2^40 ≤ b^n) :
    let A := b^(1-1:ℕ)*(b-1)
    let rate := (1:ℝ)*A/((b:ℝ)^n*(A+1:ℝ))
    2*(((b^n)^1:ℕ):ℝ)*Real.exp (-(4/5*((b:ℝ)^n)^c₀)*rate)/((0+1-0)^1:ℕ) ≤
      if b < 8 then 2*Real.exp (-Real.log ((b:ℝ)^n)/5) else 2/(b:ℝ)^n := by
  intro A rate
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have ht := tail_exp (N := (b:ℝ)^n) (by exact_mod_cast hN) hb'
  have ha : (A:ℝ) = (b:ℝ)-1 := by
    unfold A
    simp only [Nat.sub_self,pow_zero,one_mul,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
  have he : rate = ((b:ℝ)-1)/((b:ℝ)^n*b) := by unfold rate; rw [ha,sub_add_cancel,one_mul]
  rw [he]
  simp only [Nat.cast_pow,Nat.cast_one,pow_one,zero_add,Nat.sub_zero,div_one,
    show ((b:ℝ)<8) ↔ b<8 by norm_cast] at ht ⊢
  exact ht

theorem tail_job
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L R α : ℕ} {T F G : ℕ → ℕ}
    (hb : 2 ≤ b) (hn : 2 ≤ n) (hN : 2^40 ≤ b^n)
    (hL : L = ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊)
    (hr : R ≤ 600) (hS : T 0 ≤ 33554432)
    (hT : ∀ i < R, T i+F i+G i = T (i+1))
    (hF : ∀ i < R, 43*G i ≤ 7*F i)
    (hd : ⌊(L:ℝ)*Real.logb 2 b⌋₊ ≤ T R) :
    ∃ (B D : ℕ) (k : ℝ), (M b n L (T 0) α).card ≤ B ∧
      (D:ℝ) ≤ L*Real.logb 2 b ∧
      k ≤ (∑ i ∈ range R, (((min (D-T i) (F i) : ℕ)-2*((b+n+32:ℕ):ℝ))/Real.logb 2 b-(n+1:ℝ))) ∧
      (B ≤ (0:ℕ) ∨ ∃ s h : ℕ, 1 ≤ s ∧ 1 ≤ h ∧ h ≤ n ∧
      let J := (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)
      let A := b^(h-1)*(b-1)
      let rate := (s:ℝ)*A/((b:ℝ)^n*(A+s : ℝ))
      J ≤ (0:ℕ) ∧ 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/(((0:ℕ)+1-J)^s:ℕ) ≤ (if b < 8 then 2*Real.exp (-Real.log ((b:ℝ)^n)/5) else 2/(b:ℝ)^n)) := by
  have he : 0 ≤ Real.logb 2 b := zero_le_one.trans (bits_ge hb)
  refine ⟨b^n,⌊(L:ℝ)*Real.logb 2 b⌋₊,4/5*((b:ℝ)^n)^c₀,
    missing_card M hm _ _ _ _ _,Nat.floor_le (by positivity),
    tail_starts hb hn hN hL rfl hr hS hT hF hd,
    Or.inr ⟨1,1,le_rfl,le_rfl,by omega,?_,?_⟩⟩
  · simp
  · simpa only [Ico_self,sum_empty,mul_zero,zero_add,Nat.sub_self,Nat.cast_one] using
      tail_singleton hb hN

end SDig

namespace SDig

theorem telescope {m : ℕ} (f F : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, m ≤ i) (h₀ : ∀ i ≥ m, 0 ≤ f i)
    (h₁ : ∀ i ≥ m, 0 ≤ F i) (h₂ : ∀ i ≥ m, f i ≤ F i - F (i+1)) :
    ∑ i ∈ s, f i ≤ F m := by
  let u := m+s.sup id+1
  have hm : m ≤ u := by unfold u; omega
  have hsub : s ⊆ Ico m u := by
    intro i hi
    have h : i ≤ s.sup id := le_sup (f := id) hi
    exact mem_Ico.mpr ⟨hs _ hi,by unfold u; omega⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => h₀ _ (mem_Ico.mp hi).1)).trans
  apply (sum_le_sum (fun i hi => h₂ _ (mem_Ico.mp hi).1)).trans
  have he := sum_Ico_sub (fun i => -F i) hm
  simp only [neg_sub_neg] at he
  rw [he]
  exact sub_le_self _ (h₁ _ hm)

theorem columns (I : Finset (ℕ × ℕ)) (f : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (h : ∀ b ∈ I.image Prod.fst, ∀ J : Finset ℕ,
      (∀ n ∈ J, (b,n) ∈ I) → (∑ n ∈ J, f b n) ≤ q b) :
    ∑ x ∈ I, f x.1 x.2 ≤ ∑ b ∈ I.image Prod.fst, q b := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (fun x hx => mem_image_of_mem Prod.fst hx)
    (fun x => f x.1 x.2)]
  apply sum_le_sum
  intro b hb
  let K := I.filter fun x => x.1 = b
  have hm (n : ℕ) (hn : n ∈ K.image Prod.snd) : (b,n) ∈ I := by
    obtain ⟨⟨c,m⟩,hv,rfl⟩ := mem_image.mp hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
    change c = b at h₂
    subst c
    exact h₁
  have hh := h b hb (K.image Prod.snd) hm
  have hi : Set.InjOn Prod.snd (↑K : Set (ℕ × ℕ)) := by
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  rw [sum_image hi] at hh
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hh
  intro x hx
  exact congrArg (fun b => f b x.2) (mem_filter.mp hx).2

theorem inverse_powers {b : ℕ} (hb : 2 ≤ b) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2 ≤ n) :
    ∑ n ∈ s, 2/(b:ℝ)^n ≤ 2/((b:ℝ)*((b:ℝ)-1)) := by
  have hr : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h₀ : (0:ℝ) < b := by linarith
  have h₁ : (0:ℝ) < (b:ℝ)-1 := by linarith
  let F (i : ℕ) := 2*(b:ℝ)/((b:ℝ)^i*((b:ℝ)-1))
  have hF : F 2 = 2/((b:ℝ)*((b:ℝ)-1)) := by unfold F; field_simp
  rw [← hF]
  apply telescope _ F s hs (fun _ _ => by positivity) (fun _ _ => by unfold F; positivity)
  intro i _
  apply le_of_eq
  unfold F
  rw [pow_succ]
  field_simp

theorem large_bases (I : Finset (ℕ × ℕ)) (hs : ∀ j ∈ I, 8 ≤ j.1 ∧ 2 ≤ j.2) :
    ∑ j ∈ I, 2/(j.1:ℝ)^j.2 ≤ 2/7 := by
  let f (b : ℕ) := 2/((b:ℝ)*((b:ℝ)-1))
  let F (b : ℕ) := 2/((b:ℝ)-1)
  have h (b : ℕ) (hb : b ∈ I.image Prod.fst) : 8 ≤ b := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact (hs _ hj).1
  have h₀ (b : ℕ) (hb : 8 ≤ b) : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  refine (columns I (fun b n => 2/(b:ℝ)^n) f (fun b hb J hj =>
    inverse_powers (by have := h b hb; omega) J (fun n hn => (hs _ (hj n hn)).2))).trans ?_
  rw [show (2:ℝ)/7=F 8 by norm_num [F]]
  apply telescope f F _ h
  · intro b hb
    have := sub_pos.mpr (h₀ b hb)
    unfold f
    positivity
  · intro b hb
    have := sub_pos.mpr (h₀ b hb)
    unfold F
    positivity
  · intro b hb
    have h₁ := sub_pos.mpr (h₀ b hb)
    have h₂ : (0:ℝ)<b := by linarith
    unfold f F
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    apply le_of_eq
    field_simp
    ring

theorem boundary_sum (I : Finset (ℕ × ℕ)) (hs : ∀ j ∈ I, 2 ≤ j.1 ∧ 2 ≤ j.2) :
    (∑ j ∈ I, 2/(2:ℝ)^(j.1+j.2+32)) ≤ 1/1000000000 := by
  have ht (s : Finset ℕ) (hh : ∀ n ∈ s, 2 ≤ n) : (∑ n ∈ s, 2/(2:ℝ)^n) ≤ 1 := by
    have h := inverse_powers (b := 2) le_rfl s hh
    norm_num at h
    exact h
  have hb (b : ℕ) (h : b ∈ I.image Prod.fst) : 2 ≤ b := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (hs _ hj).1
  refine (columns I (fun b n => 2/(2:ℝ)^(b+n+32)) (fun b => 2/(2:ℝ)^b/2^33) ?_).trans ?_
  · intro b _ J hj
    have hn := ht J (fun n h => (hs _ (hj n h)).2)
    calc
      _ = (2/(2:ℝ)^b/2^33)*(∑ n ∈ J, 2/(2:ℝ)^n) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [pow_add,pow_add]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hn
  · rw [← sum_div]
    exact (div_le_div_of_nonneg_right (ht _ hb) (by positivity)).trans (by norm_num)

end SDig

namespace SDig

theorem fifth_root_ratio {b : ℕ} (hb : 2 ≤ b) :
    Real.exp (-Real.log b/5) ≤ 7/8 := by
  have hb' : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h := Real.log_le_log (show (0:ℝ)< (8/7)^5 by positivity)
    ((show ((8:ℝ)/7)^5 ≤ 2 by norm_num).trans hb')
  rw [Real.log_pow,Real.log_div (by norm_num) (by norm_num)] at h
  norm_num only [Nat.cast_ofNat] at h
  rw [← Real.exp_log (show (0:ℝ)<7/8 by norm_num),Real.exp_le_exp,
    Real.log_div (by norm_num) (by norm_num)]
  linarith

theorem small_column {b : ℕ} (hb : 2 ≤ b) (J : Finset ℕ)
    (hJ : ∀ n ∈ J, 2^40 ≤ b^n) :
    (∑ n ∈ J, 2*Real.exp (-Real.log ((b:ℝ)^n)/5)) ≤ 1/16 := by
  rcases J.eq_empty_or_nonempty with he|hj
  · rw [he,sum_empty]; norm_num
  let m := J.min' hj
  let f (n : ℕ) := 2*Real.exp (-Real.log ((b:ℝ)^n)/5)
  have h₀ : 8*f m ≤ 1/16 := by
    have h : (2:ℝ)^40 ≤ (b:ℝ)^m := by exact_mod_cast hJ _ (J.min'_mem hj)
    have hh := Real.log_le_log (by positivity) h
    rw [Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have he : Real.exp (-Real.log ((b:ℝ)^m)/5) ≤ Real.exp (-((8:ℕ):ℝ)*Real.log 2) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    rw [neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num)] at he
    unfold f
    linarith
  refine le_trans (telescope f (fun n => 8*f n) J (m := m) (fun _ hn => J.min'_le _ hn)
    (fun _ _ => by unfold f; positivity) (fun _ _ => by unfold f; positivity) ?_) h₀
  intro i _
  have hstep : f (i+1) ≤ f i*(7/8) := by
    have hb₀ : 0 < b := by omega
    unfold f
    rw [pow_succ,Real.log_mul (by positivity) (by positivity),neg_add,add_div,Real.exp_add,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (fifth_root_ratio hb) (by positivity)
  linarith

theorem small_bases (I : Finset (ℕ × ℕ))
    (hs : ∀ j ∈ I, 2 ≤ j.1 ∧ j.1 < 8 ∧ 2^40 ≤ j.1^j.2) :
    (∑ j ∈ I, 2*Real.exp (-Real.log ((j.1:ℝ)^j.2)/5)) ≤ 3/8 := by
  have hb : I.image Prod.fst ⊆ Ico 2 8 := by
    intro b h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact mem_Ico.mpr ⟨(hs _ hj).1,(hs _ hj).2.1⟩
  refine (columns I (fun b n => 2*Real.exp (-Real.log ((b:ℝ)^n)/5)) (fun _ => 1/16)
    (fun b h J hj => small_column (mem_Ico.mp (hb h)).1 J
      (fun n hn => (hs _ (hj n hn)).2.2))).trans ?_
  have h := card_le_card hb
  rw [Nat.card_Ico] at h
  rw [sum_const,nsmul_eq_mul]
  have hc : ((I.image Prod.fst).card:ℝ) ≤ 6 := by exact_mod_cast h
  linarith

end SDig

namespace SDig

theorem tail_sum (I : Finset (ℕ × ℕ))
    (hs : ∀ j ∈ I, 2 ≤ j.1 ∧ 2 ≤ j.2 ∧ 2^40 ≤ j.1^j.2) :
    (∑ j ∈ I, (if j.1 < 8 then 2*Real.exp (-Real.log ((j.1:ℝ)^j.2)/5) else 2/(j.1:ℝ)^j.2)) ≤ 3/8 + 2/7 := by
  rw [sum_ite]
  refine add_le_add (small_bases _ ?_) (large_bases _ ?_)
  · intro j hj
    obtain ⟨hi,hb⟩ := mem_filter.mp hj
    exact ⟨(hs j hi).1,hb,(hs j hi).2.2⟩
  · intro j hj
    obtain ⟨hi,hb⟩ := mem_filter.mp hj
    exact ⟨le_of_not_gt hb,(hs j hi).2.1⟩

theorem total_cost (I : Finset (ℕ × ℕ)) {R : ℕ}
    (hs : ∀ j ∈ I, 2 ≤ j.1 ∧ 2 ≤ j.2) (hr : R ≤ 600)
    (hc : (I.filter (fun j => j.1^j.2 < 2^40)).card ≤ 2^21) :
    (∑ j ∈ I, (if j.1^j.2 < 2^40 then (1:ℝ)/2^24 else if j.1 < 8 then 2*Real.exp (-Real.log ((j.1:ℝ)^j.2)/5) else 2/(j.1:ℝ)^j.2)) +
      R*(∑ j ∈ I,2/(2:ℝ)^(j.1+j.2+32)) < 1 := by
  rw [sum_ite,sum_const,nsmul_eq_mul]
  have h₁ : ((I.filter (fun j => j.1^j.2 < 2^40)).card:ℝ) ≤ 2^21 := by exact_mod_cast hc
  have h₂ := tail_sum (I.filter (fun j => ¬ (j.1^j.2 < 2^40))) (fun j hj => by
    obtain ⟨hi,hn⟩ := mem_filter.mp hj
    exact ⟨(hs _ hi).1,(hs _ hi).2,le_of_not_gt hn⟩)
  have h₃ := boundary_sum I hs
  have h₄ : (R:ℝ) ≤ 600 := by exact_mod_cast hr
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show (0:ℝ) ≤ R by positivity)
  refine lt_of_le_of_lt (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁
    (by norm_num : (0:ℝ) ≤ 1 / 2^24)) h₂) h₅) ?_
  linarith

end SDig

namespace SDig

theorem seed_cell
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {b n L S B α : ℕ} (hb : 2 ≤ b)
    (hv : ∃ r y : ℕ, r ≤ L ∧ y*2^S ≤ α*b^r ∧ (α+1)*b^r ≤ (y+1)*2^S ∧
      (range (b^n) \ ((range (r+1-n)).image (fun i => y/b^i%b^n))).card ≤ B) :
    (M b n L S α).card ≤ B := by
  obtain ⟨r,y,hl,h₁,h₂,hc⟩ := hv
  refine (card_le_card ?_).trans hc
  intro w hw
  obtain ⟨h₀,x,hx,hf,hmiss⟩ := (hm _ _ _ _ _ _).mp hw
  refine mem_sdiff.mpr ⟨mem_range.mpr h₀,?_⟩
  have hb' : 0 < b := by omega
  have h := cell_inside (by positivity) (by positivity) h₁ h₂ hx (by push_cast; exact hf)
  push_cast at h
  intro hin
  obtain ⟨i,hi,hiw⟩ := mem_image.mp hin
  have hi' := mem_range.mp hi
  rw [← h] at hiw
  have hh := read_segment x hb' (L := r) (j := 0) (i := i) (n := n) (by omega)
  rw [zero_add,read_low (by omega : i+n ≤ r)] at hh
  rw [hh] at hiw
  exact hmiss _ (by omega) hiw

theorem seed_bound
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {T : ℕ → ℕ} {α : ℕ} (ht : T 0 = 33554432)
    (hc : ∀ b n : ℕ, 2 ≤ b → 2 ≤ n → b^n < 2^40 →
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    D < 402653184 →
    ∃ r y : ℕ, r ≤ L ∧ y*2^33554432 ≤ α*b^r ∧ (α+1)*b^r ≤ (y+1)*2^33554432 ∧
      (range (b^n) \ ((range (r+1-n)).image (fun i => y/b^i%b^n))).card ≤ B) :
    ∀ b n : ℕ, 2 ≤ b → 2 ≤ n → b^n < 2^40 →
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    (M b n L (T 0) α).card ≤ B := by
  intro b n hb hn hN L D B
  rw [ht]
  by_cases hd : D < 402653184
  · exact seed_cell M hm hb (hc b n hb hn hN hd)
  · have hd' : ¬ D < 34844987 := by omega
    unfold B
    rw [if_neg hd',if_neg hd]
    exact missing_card M hm _ _ _ _ _

theorem extend_rounds {T F G : ℕ → ℕ} {R : ℕ}
    (hT : ∀ i < R, T i+F i+G i = T (i+1) ∧ 43*G i ≤ 7*F i)
    (u : ℕ) :
    ∃ T' F' G' : ℕ → ℕ,
      (∀ i ≤ R, T' i = T i) ∧ (∀ i < R, F' i = F i ∧ G' i = G i) ∧
      u ≤ T' (R+1) ∧
      (∀ i < R+1, T' i+F' i+G' i = T' (i+1)) ∧
      (∀ i < R+1, 43*G' i ≤ 7*F' i) := by
  refine ⟨fun i => if i ≤ R then T i else T R+u, fun i => if i < R then F i else u,
    fun i => if i < R then G i else 0,?_,?_,?_,?_,?_⟩
  · exact fun _ h => if_pos h
  · exact fun _ h => ⟨if_pos h,if_pos h⟩
  · simp
  · intro i hi
    dsimp only
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|rfl
    · rw [if_pos h.le,if_pos h,if_pos h,if_pos (by omega : i+1 ≤ R)]
      exact (hT i h).1
    · simp
  · intro i hi
    dsimp only
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|rfl
    · rw [if_pos h,if_pos h]
      exact (hT i h).2
    · simp

end SDig

namespace SDig

theorem extend_fees {ι : Type} {I J : Finset ι} {R : ℕ} {G G' : ℕ → ℕ}
    {d fee : ι → ℕ} (p : ι → Prop) [DecidablePred p] (hsub : I.filter p ⊆ J)
    (hcap : ∀ i < R, ∑ j ∈ J with d j = i+1, fee j ≤ G i)
    (hd : ∀ j ∈ J, d j ≤ R) (he : ∀ i < R, G' i = G i) :
    ∀ i < R+1, ∑ j ∈ I with (if p j then d j else R+1) = i+1,
      (if p j then fee j else 0) ≤ G' i := by
  intro i hi
  rw [← sum_filter]
  have hs : ((I.filter fun j => (if p j then d j else R+1) = i+1).filter p) ⊆
      (J.filter fun j => d j = i+1) := by
    intro j hj
    obtain ⟨ha,hp⟩ := mem_filter.mp hj
    obtain ⟨hi,hq⟩ := mem_filter.mp ha
    rw [if_pos hp] at hq
    exact mem_filter.mpr ⟨hsub (mem_filter.mpr ⟨hi,hp⟩),hq⟩
  refine (sum_le_sum_of_subset hs).trans ?_
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|rfl
  · rw [he i h]
    exact hcap i h
  · have h₀ : (J.filter fun j => d j = i+1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hj',heq⟩ := mem_filter.mp hj
      have := hd j hj'
      omega
    rw [h₀,sum_empty]
    exact Nat.zero_le _

theorem preserve_length {b n g d D R : ℕ} {T F T' F' : ℕ → ℕ}
    (hd : d ≤ R) (hT : ∀ i ≤ R, T' i = T i)
    (hF : ∀ i < R, F' i = F i) :
    ((↑(∑ i ∈ range d, min (D-T i) (F i)):ℝ)-d*(2*(g:ℝ)))/Real.logb 2 b-d*(n+1:ℝ) ≤
      ∑ i ∈ range d, (((min (D-T' i) (F' i):ℕ)-2*(g:ℝ))/Real.logb 2 b-(n+1:ℝ)) := by
  rw [← starts_identity]
  apply le_of_eq
  apply sum_congr rfl
  intro i hi
  have h := mem_range.mp hi
  rw [hT i (by omega),hF i (by omega)]

end SDig

namespace SDig

set_option maxHeartbeats 1300000 in
theorem combined
    (M : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ)
    (hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
    {I J : Finset (ℕ × ℕ)} {R : ℕ} {T F G : ℕ → ℕ}
    {m d fee : ℕ × ℕ → ℕ} (hsub : (I.filter (fun j : ℕ × ℕ => j.1^j.2 < 2^40)) ⊆ J)
    (hcap : ∀ i < R, T i+F i+G i = T (i+1) ∧ 43*G i ≤ 7*F i ∧
      ∑ j ∈ J with d j = i+1, fee j ≤ G i)
    (hprice : ∀ j ∈ J,
    let b := j.1
    let n := j.2
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    let g := b+n+32
    let u := d j
    let v := m j
    let k := ((↑(∑ i ∈ range u, min (D-T i) (F i)):ℝ)-u*(2*(g:ℝ)))/Real.logb 2 b-u*(n+1:ℝ)
    1 ≤ u ∧ u ≤ R ∧
    (v = 0 ∨ ((((v*n+1:ℕ):ℝ)*Real.logb 2 b)+3 ≤ fee j ∧
      (T u:ℝ) ≤ L*Real.logb 2 b)) ∧
    (B ≤ v ∨ ∃ s h : ℕ, 1 ≤ s ∧ 1 ≤ h ∧ h ≤ n ∧
      let J := (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)
      let A := b^(h-1)*(b-1)
      let rate := (s:ℝ)*A/((b:ℝ)^n*(A+s : ℝ))
      J ≤ v ∧ 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/((v+1-J)^s:ℕ) ≤ 1/2^24))
    (hvalid : ∀ j ∈ I, 2 ≤ j.1 ∧ 2 ≤ j.2)
    (hJ : J.card ≤ 2^21) (hr : R < 600)
    (ht : T 0 = 33554432) {α : ℕ} (hα : α < 2^T 0)
    (hB : ∀ b n : ℕ, 2 ≤ b → 2 ≤ n → b^n < 2^40 →
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    (M b n L (T 0) α).card ≤ B)
    {L : ℕ → ℕ → ℕ} (hL : ∀ b n, L b n = ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊) :
    ∃ t a : ℕ, a < 2^t ∧ ∀ j ∈ I, M j.1 j.2 (L j.1 j.2) t a = ∅ := by
  classical
  let maxD := I.sup (fun j : ℕ × ℕ => ⌊((L j.1 j.2):ℝ)*Real.logb 2 j.1⌋₊)
  obtain ⟨T',F',G',hT,hFG,hmax,hbits,hwidth⟩ := extend_rounds
    (fun i hi => ⟨(hcap i hi).1,(hcap i hi).2.1⟩) maxD
  have hd (j : ℕ × ℕ) (hj : j ∈ J) : d j ≤ R := (hprice j hj).2.1
  have hfee := extend_fees (d := d) (fee := fee) _ hsub (fun i hi => (hcap i hi).2.2)
    hd (fun i hi => (hFG i hi).2)
  have ht' := hT 0 (Nat.zero_le R)
  refine ⟨T' (R+1),schedule M hm I Prod.fst Prod.snd (fun j => L j.1 j.2)
    (fun j : ℕ × ℕ => if j.1^j.2 < 2^40 then m j else 0)
    (fun j : ℕ × ℕ => if j.1^j.2 < 2^40 then d j else R+1)
    (fun j : ℕ × ℕ => if j.1^j.2 < 2^40 then fee j else 0)
    (fun j => if j.1^j.2 < 2^40 then (1:ℝ)/2^24 else if j.1 < 8 then 2*Real.exp (-Real.log ((j.1:ℝ)^j.2)/5) else 2/(j.1:ℝ)^j.2)
    T' F' G' (R+1) α (by omega) hbits (by rw [ht']; exact hα) hfee
    (total_cost I hvalid (by omega) ((card_le_card hsub).trans hJ)) ?_⟩
  intro j hj
  obtain ⟨hb,hn⟩ := hvalid _ hj
  dsimp only
  refine ⟨hb,hn,?_⟩
  by_cases hsmall : j.1^j.2 < 2^40
  · simp only [if_pos hsmall]
    have hj' := hsub (mem_filter.mpr ⟨hj,hsmall⟩)
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hprice j hj'
    rw [hL]
    refine ⟨h₁,h₂.trans (Nat.le_succ _),by positivity,?_,?_⟩
    · rw [hT _ h₂]
      exact h₃
    · have hh := hB j.1 j.2 hb hn hsmall
      have he : 0 ≤ Real.logb 2 j.1 := zero_le_one.trans (bits_ge hb)
      rw [ht']
      exact ⟨_,_,_,hh,Nat.floor_le (by positivity),
        preserve_length h₂ hT (fun i hi => (hFG i hi).1),h₄⟩
  · simp only [if_neg hsmall]
    have hh : ⌊((L j.1 j.2):ℝ)*Real.logb 2 j.1⌋₊ ≤ maxD :=
      le_sup (f := fun j : ℕ × ℕ => ⌊((L j.1 j.2):ℝ)*Real.logb 2 j.1⌋₊) hj
    refine ⟨by omega,le_rfl,?_,Or.inl trivial,?_⟩
    · split <;> positivity
    · exact tail_job M hm hb hn (le_of_not_gt hsmall) (hL j.1 j.2) (by omega)
        (by rw [ht',ht]) hbits hwidth (hh.trans hmax)

end SDig

/-- Finite check of the starting interval. The finite image
reads one integer from right to left. -/
def H1 : Prop :=
  let S : ℕ := 33554432
  ∃ α < 2^S, ∀ b n : ℕ, 2 ≤ b → 2 ≤ n → b^n < 2^40 →
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    D < 402653184 →
    ∃ r y : ℕ, r ≤ L ∧ y*2^S ≤ α*b^r ∧ (α+1)*b^r ≤ (y+1)*2^S ∧
      (range (b^n) \ ((range (r+1-n)).image (fun i => y/b^i%b^n))).card ≤ B

/-- Finite reserve calculation. Only the entries up to R and the
pairs in the finite table J enter the test. T is cumulative length, F and G are
the free and reserved lengths, d gives the round due, m the word budget. -/
def H2 : Prop :=
  ∃ (J : Finset (ℕ × ℕ)) (R : ℕ) (T F G : ℕ → ℕ) (m d fee : ℕ × ℕ → ℕ),
    J.card ≤ 2^21 ∧ R < 600 ∧ T 0 = 33554432 ∧
    (∀ b n : ℕ, 2 ≤ b → 2 ≤ n → b^n < 2^40 → (b,n) ∈ J) ∧
    (∀ i < R, T i+F i+G i = T (i+1) ∧ 43*G i ≤ 7*F i ∧
      ∑ j ∈ J with d j = i+1, fee j ≤ G i) ∧
    ∀ j ∈ J,
    let b := j.1
    let n := j.2
    let L := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
    let D := ⌊(L:ℝ)*Real.logb 2 b⌋₊
    let B := if D < 34844987 then 0 else if D < 402653184 then
      ⌊(b:ℝ)^n*Real.exp (-(47*33554432)/(50*(b:ℝ)^n*Real.logb 2 b))⌋₊
    else b^n
    let g := b+n+32
    let u := d j
    let v := m j
    let k := ((↑(∑ i ∈ range u, min (D-T i) (F i)):ℝ)-u*(2*(g:ℝ)))/Real.logb 2 b-u*(n+1:ℝ)
    1 ≤ u ∧ u ≤ R ∧
    (v = 0 ∨ ((((v*n+1:ℕ):ℝ)*Real.logb 2 b)+3 ≤ fee j ∧
      (T u:ℝ) ≤ L*Real.logb 2 b)) ∧
    (B ≤ v ∨ ∃ s h : ℕ, 1 ≤ s ∧ 1 ≤ h ∧ h ≤ n ∧
      let J := (2*s-1)*(∑ r ∈ Ico 1 h, b^r)+(s-1)
      let A := b^(h-1)*(b-1)
      let rate := (s:ℝ)*A/((b:ℝ)^n*(A+s : ℝ))
      J ≤ v ∧ 2*((B^s:ℕ):ℝ)*Real.exp (-k*rate)/((v+1-J)^s:ℕ) ≤ 1/2^24)

open SDig

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @OMA.S_sharp_exponent_for_absolute_disjunctiveness.main := by
  classical
  intro h1 h2
  obtain ⟨α,hα,hprefix⟩ := h1
  obtain ⟨J,R,T,F,G,m,d,fee,hJ,hr,ht,hsub,hcap,hprice⟩ := h2
  let L (b n : ℕ) := ⌊(b:ℝ)^((n:ℝ)*c₀)⌋₊
  let M (b n L t a : ℕ) := (range (b^n)).filter (fun w =>
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w)
  have hm : ∀ b n L t a w, w ∈ M b n L t a ↔ w < b^n ∧
    ∃ x : ℝ, 0 ≤ x ∧ ⌊x*(2:ℝ)^t⌋₊ = a ∧
      ∀ j, j+n ≤ L → ⌊x*(b:ℝ)^(j+n)⌋₊ % b^n ≠ w := by
    simp only [M,mem_filter,mem_range,implies_true]
  apply simultaneous M hm L
  intro I hi
  have hs : I.filter (fun j => j.1^j.2 < 2^40) ⊆ J := by
    intro j hj
    obtain ⟨hj,hN⟩ := mem_filter.mp hj
    exact hsub _ _ (hi j hj).1 (hi j hj).2 hN
  exact combined M hm hs hcap hprice hi hJ hr ht (α := α) (by rw [ht]; exact hα)
    (seed_bound M hm ht hprefix) (fun _ _ => rfl)

end OMA.R_sharp_exponent_for_absolute_disjunctiveness_R1

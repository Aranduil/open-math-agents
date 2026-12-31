import OMAReductions.R_oeis_a387991_R1
import Mathlib

/-!
# Growth and reflection for weighted prime sums

Source: Zhi-Wei Sun, OEIS A387991 and MathOverflow 501365.
Credit: @kumagi

The unconditional theorem ordered_count gives a lower bound for the
number of distinct represented integers up to n. Four index blocks have
prime cutoffs 2^s, 2^(2s), 2^(4s), 2^(8s). Each block has gaps larger
than the diameter of the sums constructed using previous blocks.

H1 is proved by growth. For a missing n every term x ≤ n/4 reflects
to a triple-sum exception n-x. Four such exceptions would therefore
have a large sumset, contradicting the open estimate H2. The remaining
finite input H3 is a single bitset equality. Its numerical evaluation
is not used as a proof. The implication finite_transfer is proved below.
-/

namespace OMA.R_oeis_a387991_R1_H2_R2
open OMA.S_oeis_a387991 Finset Filter
open scoped Classical Pointwise
noncomputable section

/-- A family of distinct sums of four weighted primes at four scales. -/
def H1 : Prop :=
  ∀ n : ℕ, 2^16 ≤ n →
    let W (i : ℕ) := i * prime i
    let A := ((Icc 1 n).image W).filter fun x => 4*x ≤ n
    let s := Nat.log 2 n / 16
    let b (k d : ℕ) := max 1 (2^k / (d*s))
    let M := b s 2048 * b (2*s) 512 * b (4*s) 128 * b (8*s) 32
    M ≤ (A + A + A + A).card

/-- Bound on sums of four triple-sum exceptions in the last quarter. -/
def H2 : Prop :=
  ∀ n : ℕ, 2^24 ≤ n →
    let W (i : ℕ) := i * prime i
    let s := Nat.log 2 n / 16
    let b (k d : ℕ) := max 1 (2^k / (d*s))
    let M := b s 2048 * b (2*s) 512 * b (4*s) 128 * b (8*s) 32
    let B := (Icc 1 n).image W
    let E := (Icc (n-n/4) n) \ (B + B + B)
    (E + E + E + E).card < M

/-- One finite bitset computation. Bit j in T records a three-term sum. -/
def H3 : Prop :=
  let L := ((List.range 12000).filter fun p => decide (Nat.Prime p)).map
    fun p => (Nat.count Nat.Prime p + 1)*p
  let step (x : ℕ) := L.foldr (fun w r => (x <<< w) ||| r) 0
  let T := step (step (step 1))
  let cover := (T <<< 2) ||| (T <<< 6) ||| (T <<< 15) ||| (2^200001-1)
  cover % (2^(2^24)) = 2^(2^24)-1

theorem dyadic_count : ∀ k : ℕ, 1 ≤ k → 2^k ≤ 2*k*Nat.primeCounting (2^k) := by
  intro k hk
  by_cases h : k < 3
  · interval_cases k <;> decide
  have a : 2*(k+1) ≤ 2^k := by
    have g : 3 ≤ k := by omega
    induction k, g using Nat.le_induction with
    | base => decide
    | succ k h ih => rw [pow_succ]; omega
  have p : 0 < Real.log 2 := by exact Real.log_pos (by norm_num)
  have q : (1:ℝ) < ↑((2:ℕ)^k) := by exact_mod_cast (show 1 < 2^k by omega)
  have t := (div_le_iff₀ (Real.log_pos q)).mp (Chebyshev.pi_ge (2^k))
  have e : Real.log (↑((2:ℕ)^k) + 1 : ℝ) ≤ Real.log ((2:ℝ)^(k+1)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show 2^k + 1 ≤ 2^(k+1) by rw [pow_succ];omega)
  have r : 2*((k:ℝ)+1) ≤ (2:ℝ)^k := by exact_mod_cast a
  rw [Real.log_pow] at e
  push_cast at e t
  rw [Real.log_pow] at t
  have b : (2:ℝ)^k ≤ 2*k*(Nat.primeCounting (2^k):ℝ) := by
    apply le_of_mul_le_mul_right _ p
    linarith only [t,e,mul_le_mul_of_nonneg_right r p.le]
  exact_mod_cast b

private lemma prime_upper {i t : ℕ} (hi : 1 ≤ i) (h : i ≤ Nat.primeCounting t) :
    prime i ≤ t := by
  by_contra! l
  have e := Nat.monotone_primeCounting' (show t+1 ≤ Nat.nth Nat.Prime (i-1) from l)
  rw [Nat.primeCounting'_nth_eq,← Nat.primeCounting_eq_primeCounting'_succ] at e
  omega

private lemma weight_gap {i j b : ℕ} (hi : b ≤ i) (h : i < j) :
    i * prime i + b ≤ j * prime j := by
  have mono : prime i ≤ prime j := Nat.nth_monotone Nat.infinite_setOfPred_prime
    (Nat.sub_le_sub_right h.le _)
  have lower : b ≤ prime i := by
    unfold prime
    have := Nat.add_two_le_nth_prime (i-1)
    omega
  calc
    _ ≤ (i+1)*prime i := by rw [add_mul,one_mul];omega
    _ ≤ _ := Nat.mul_le_mul h mono

/- One block. The old sums have diameter strictly smaller than b.
A new index is in [b,2b), so its weight determines that index even
after adding any of the old sums. The new diameter fits the next block. -/
set_option maxHeartbeats 1400000 in
private lemma grow {n k D : ℕ} (hk : 1 ≤ k)
    (hd : 8 ≤ D) (l : 4*k ≤ D) (cap : 2^(2*k) ≤ n) (hn : 8 ≤ n)
    (S : Finset ℕ) :
  let W (i : ℕ) := i * prime i
  let A := ((Icc 1 n).image W).filter fun x => 4*x ≤ n
  let b := max 1 (2^k / D)
  let c := max 1 (2^(2*k) / (D/4))
  (∀ x ∈ S, ∀ y ∈ S, x < y+b) →
  ∃ T : Finset ℕ, T ⊆ S + A ∧ T.card = S.card * b ∧
    ∀ x ∈ T, ∀ y ∈ T, x < y+c := by
  intro W A b c diam
  let q := 2^k
  have eq : 2^(2*k) = q*q := by rw [mul_comm,pow_mul,pow_two]
  have pos : 1 ≤ q := Nat.one_le_pow _ _ (by decide)
  have bpos : 1 ≤ b := le_max_left _ _
  have lower (u : ℕ) : 1 ≤ prime u := by
    unfold prime
    have := Nat.add_two_le_nth_prime (u-1)
    omega
  have size (ne : b ≠ 1) : b*D ≤ q := by
    have e : b = q / D := by unfold b q at *;omega
    rw [e]
    exact Nat.div_mul_le_self _ _
  have bound (ne : b ≠ 1) (i : ℕ) (mi : i < b) :
      W (b+i) ≤ 2*b*q := by
    apply Nat.mul_le_mul (by omega)
    apply prime_upper (by omega)
    have t : 2*b ≤ Nat.primeCounting q := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < 2*k)
      calc
        _ = b*(4*k) := by ring
        _ ≤ b*D := Nat.mul_le_mul_left _ l
        _ ≤ q := size ne
        _ ≤ _ := dyadic_count k hk
    omega
  have inside (i : ℕ) (mi : i < b) : W (b+i) ∈ A := by
    have upper : 4*W (b+i) ≤ n := by
      by_cases ne : b = 1
      · have : i = 0 := by omega
        rw [ne,this]
        simpa [W,prime,Nat.nth_prime_zero_eq_two] using hn
      have t : 8*b ≤ q := (Nat.mul_le_mul_right _ hd).trans
        (by rw [mul_comm];exact size ne)
      rw [eq] at cap
      exact (Nat.mul_le_mul_left 4 (bound ne i mi)).trans
        ((show 4*(2*b*q) = (8*b)*q by ring).le.trans ((Nat.mul_le_mul_right _ t).trans cap))
    have le : b+i ≤ W (b+i) := Nat.le_mul_of_pos_right _ (lower _)
    exact mem_filter.mpr ⟨mem_image.mpr ⟨b+i,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩,upper⟩
  let F (a : ℕ × ℕ) := a.1 + W (b+a.2)
  have strict {x y i j : ℕ} (m : x ∈ S) (t : y ∈ S) (lt : i < j) :
      x + W (b+i) < y + W (b+j) := by
    have g : W (b+i) + b ≤ W (b+j) := weight_gap (by omega) (by omega)
    have := diam x m y t
    omega
  refine ⟨(S ×ˢ range b).image F,?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨y,i⟩,m,rfl⟩ := mem_image.mp hx
    obtain ⟨a,d⟩ := mem_product.mp m
    exact mem_add.mpr ⟨y,a,_,inside i (mem_range.mp d),rfl⟩
  · rw [card_image_of_injOn,card_product,card_range]
    rintro ⟨x,i⟩ mx ⟨y,j⟩ my e
    have s : x ∈ S := (mem_product.mp mx).1
    have t : y ∈ S := (mem_product.mp my).1
    change x + W (b+i) = y + W (b+j) at e
    rcases lt_trichotomy i j with d|rfl|d
    · exact ((strict s t d).ne e).elim
    · exact Prod.ext (Nat.add_right_cancel e) rfl
    · exact ((strict t s d).ne e.symm).elim
  · intro _ mx _ my
    obtain ⟨⟨x,i⟩,m,rfl⟩ := mem_image.mp mx
    obtain ⟨⟨y,j⟩,t,rfl⟩ := mem_image.mp my
    obtain ⟨a,d⟩ := mem_product.mp m
    obtain ⟨a',d'⟩ := mem_product.mp t
    have u : i < b := mem_range.mp d
    have v : j < b := mem_range.mp d'
    have w := diam x a y a'
    change x + W (b+i) < y + W (b+j) + c
    by_cases ne : b = 1
    · have : i = j := by omega
      rw [this]
      have : 1 ≤ c := le_max_left _ _
      omega
    have csize : 4*b*q ≤ c := by
      refine le_trans ?_ (le_max_right _ _)
      rw [Nat.le_div_iff_mul_le (by omega),eq]
      calc
        _ = b * (4 * (D/4)) * q := by ring
        _ ≤ b * D * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ ≤ _ := Nat.mul_le_mul_right _ (size ne)
    have lo : b ≤ b*q := Nat.le_mul_of_pos_right _ pos
    have hi := bound ne i u
    rw [mul_assoc] at csize hi
    omega

set_option maxHeartbeats 2200000 in
theorem growth : H1 := by
  intro n hn W A s b M
  have g : 1 ≤ s := by
    have t := Nat.log_mono_right (b := 2) hn
    rw [Nat.log_pow (by decide)] at t
    unfold s
    omega
  have h : 2^(16*s) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 16*s ≤ Nat.log 2 n by unfold s; omega)).trans
        (Nat.pow_log_le_self 2 (by omega))
  have cap (k : ℕ) (hk : k ≤ 8*s) : 2^(2*k) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*k ≤ 16*s)).trans h
  have start : ∀ x ∈ ({0} : Finset ℕ), ∀ y ∈ ({0} : Finset ℕ), x < y + b s 2048 := by
    simp [b]
  obtain ⟨T,a,t,r⟩ := grow (D := 2048*s) g (by omega) (by omega)
    (cap s (by omega)) (by omega) {0} start
  rw [show 2048*s/4 = 512*s by omega] at r
  obtain ⟨U,c,u,l⟩ := grow (D := 512*s) (by omega) (by omega) (by omega)
    (cap (2*s) (by omega)) (by omega) T r
  rw [show 512*s/4 = 128*s by omega,show 2*(2*s) = 4*s by omega] at l
  obtain ⟨V,d,v,m⟩ := grow (D := 128*s) (by omega) (by omega) (by omega)
    (cap (4*s) (by omega)) (by omega) U l
  rw [show 128*s/4 = 32*s by omega,show 2*(4*s) = 8*s by omega] at m
  obtain ⟨X,e,x,_⟩ := grow (D := 32*s) (by omega) (by omega) (by omega)
    (cap (8*s) (by omega)) (by omega) V m
  have za : T ⊆ A := by
    intro w hw
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_add.mp (a hw)
    rw [mem_singleton.mp hy,zero_add]; exact hz
  have sub : X ⊆ A+A+A+A := e.trans (add_subset_add
    (d.trans (add_subset_add (c.trans (add_subset_add za (Subset.refl A))) (Subset.refl A)))
    (Subset.refl A))
  have eq : X.card = M := by
    rw [x,v,u,t,card_singleton,one_mul]
  exact eq.ge.trans (card_le_card sub)


/-- A power-law lower bound at every cutoff, with a logarithmic loss.
Here A consists of the weighted prime terms up to n/4. -/
theorem power_bound (n : ℕ) (hn : 2^16 ≤ n) :
    let W (i : ℕ) := i * prime i
    let A := ((Icc 1 n).image W).filter fun x => 4*x ≤ n
    let s := Nat.log 2 n / 16
    n^15 ≤ (2^51 * s^4 * (A+A+A+A).card)^16 := by
  intro W A s
  let b (k d : ℕ) := max 1 (2^k / (d*s))
  let M := b s 2048 * b (2*s) 512 * b (4*s) 128 * b (8*s) 32
  have g : M ≤ (A+A+A+A).card := growth n hn
  have hs : 1 ≤ s := by
    have t := Nat.log_mono_right (b := 2) hn
    rw [Nat.log_pow (by decide)] at t
    unfold s
    omega
  have mass (k d : ℕ) (p : 1 ≤ d) : 2^k ≤ d*s*(2*b k d) := by
    have t := Nat.lt_mul_div_succ (2^k) (by positivity : 0 < d*s)
    exact t.le.trans (Nat.mul_le_mul_left _ (by unfold b;omega))
  have lb : 2^(15*s) ≤ 2^36 * s^4 * M := by
    calc
      _ = 2^s * 2^(2*s) * 2^(4*s) * 2^(8*s) := by
        simp only [← pow_add];congr 1;omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (mass s 2048 (by decide))
        (mass (2*s) 512 (by decide))) (mass (4*s) 128 (by decide))) (mass (8*s) 32 (by decide))
      _ = _ := by unfold M; ring
  have hi : n ≤ 2^(16*(s+1)) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold s;omega))
  calc
    _ ≤ (2^(16*(s+1)))^15 := Nat.pow_le_pow_left hi _
    _ = (2^15*2^(15*s))^16 := by
      rw [← pow_add,← pow_mul,← pow_mul];congr 1;ring
    _ ≤ (2^15*(2^36*s^4*M))^16 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ lb) _
    _ = (2^51*s^4*M)^16 := by ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ g) _

/-- Reflection of each of four summands around n gives an injective
map on their sums, regardless of how many representations each has. -/
theorem reflected {n : ℕ} {A E : Finset ℕ}
    (h : ∀ x ∈ A, 4*x ≤ n ∧ n-x ∈ E) :
    (A+A+A+A).card ≤ (E+E+E+E).card := by
  have aux (u : ℕ) (m : u ∈ A+A+A+A) :
      u ≤ n ∧ 4*n-u ∈ E+E+E+E := by
    obtain ⟨w,m1,d,hd,rfl⟩ := mem_add.mp m
    obtain ⟨v,m2,c,hc,rfl⟩ := mem_add.mp m1
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp m2
    obtain ⟨ea,fa⟩ := h a ha
    obtain ⟨eb,fb⟩ := h b hb
    obtain ⟨ec,fc⟩ := h c hc
    obtain ⟨ed,fd⟩ := h d hd
    have s := mem_add.mpr ⟨_,fa,_,fb,rfl⟩
    have t := mem_add.mpr ⟨_,s,_,fc,rfl⟩
    exact ⟨by omega,mem_add.mpr ⟨_,t,_,fd,by omega⟩⟩
  apply card_le_card_of_injOn (fun u => 4*n-u)
  · exact fun u m => (aux u m).2
  · intro u m v t e
    have := (aux u m).1
    have := (aux v t).1
    change 4*n-u = 4*n-v at e
    omega

private lemma put_in_order (W : ℕ → ℕ) (n N : ℕ)
    (h : n ∈ (Icc 1 N).image W + (Icc 1 N).image W + (Icc 1 N).image W +
      (Icc 1 N).image W) :
    ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧ n = W i + W j + W k + W m := by
  obtain ⟨u,h1,d,hd,e⟩ := mem_add.mp h
  obtain ⟨v,h2,c,hc,e'⟩ := mem_add.mp h1
  obtain ⟨a,ha,b,hb,e''⟩ := mem_add.mp h2
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hd
  have sort4 (a b c d : ℕ) (l : 1 ≤ a) (x : a ≤ b) (y : b ≤ c) (z : 1 ≤ d)
      (t : W a + W b + W c + W d = n) :
      ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧ n = W i + W j + W k + W m := by
    rcases le_total d a with q|q
    · exact ⟨d,a,b,c,z,q,x,y,by omega⟩
    rcases le_total d b with r|r
    · exact ⟨a,d,b,c,l,q,r,y,by omega⟩
    rcases le_total d c with s|s
    · exact ⟨a,b,d,c,l,x,r,s,by omega⟩
    exact ⟨a,b,c,d,l,x,y,s,t.symm⟩
  suffices r : ∃ a b c, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ W a + W b + W c = u by
    obtain ⟨a,b,c,l,x,y,t⟩ := r
    exact sort4 a b c m l x y (mem_Icc.mp hm).1 (by omega)
  have l := (mem_Icc.mp hi).1
  have r := (mem_Icc.mp hj).1
  have s := (mem_Icc.mp hk).1
  rcases le_total i j with x|x
  · rcases le_total k i with t|t
    · exact ⟨k,i,j,s,t,x,by omega⟩
    rcases le_total k j with z|z
    · exact ⟨i,k,j,l,t,z,by omega⟩
    exact ⟨i,j,k,l,x,z,by omega⟩
  · rcases le_total k j with t|t
    · exact ⟨k,j,i,s,t,x,by omega⟩
    rcases le_total k i with z|z
    · exact ⟨j,k,i,r,t,z,by omega⟩
    exact ⟨j,i,k,r,x,z,by omega⟩

/-- In the original indexing, count distinct integers with a representation,
not quadruples. The exponent in the resulting lower bound is 15/16. -/
theorem ordered_count (n : ℕ) (hn : 2^16 ≤ n) :
    let s := Nat.log 2 n / 16
    let R := (range (n+1)).filter fun t =>
      ∃ i j k m : ℕ, 1 ≤ i ∧ i ≤ j ∧ j ≤ k ∧ k ≤ m ∧
        t = i * prime i + j * prime j + k * prime k + m * prime m
    n^15 ≤ (2^51 * s^4 * R.card)^16 := by
  intro s R
  let W (i : ℕ) := i * prime i
  let B := (Icc 1 n).image W
  let A := B.filter fun x => 4*x ≤ n
  have l : A ⊆ B := filter_subset _ _
  have sub : A+A+A+A ⊆ R := by
    intro x m
    have r := put_in_order W x n ((add_subset_add
      (add_subset_add (add_subset_add l l) l) l) m)
    refine mem_filter.mpr ⟨mem_range.mpr ?_,r⟩
    obtain ⟨u,h1,d,hd,rfl⟩ := mem_add.mp m
    obtain ⟨v,h2,c,hc,rfl⟩ := mem_add.mp h1
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp h2
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    have := (mem_filter.mp hc).2
    have := (mem_filter.mp hd).2
    omega
  exact (power_bound n hn).trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (card_le_card sub)) _)

private lemma shifted {a b n : ℕ} (h : (a <<< b).testBit n = true) :
    b ≤ n ∧ a.testBit (n-b) = true := by
  simpa [Nat.testBit_shiftLeft] using h

private lemma decode (L : List ℕ) (a n : ℕ)
    (h : (L.foldr (fun w r => (a <<< w) ||| r) 0).testBit n = true) :
    ∃ w ∈ L, w ≤ n ∧ a.testBit (n-w) = true := by
  induction L with
  | nil => simp at h
  | cons b L ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with f|f
    · exact ⟨b,List.mem_cons_self,shifted f⟩
    · obtain ⟨w,m,t⟩ := ih f
      exact ⟨w,List.mem_cons_of_mem b m,t⟩

/- Soundness of the one finite computation. Each set bit gives
three weighted prime terms and one of the first three shifts. -/
set_option maxHeartbeats 1000000 in
theorem finite_transfer (h : H3) (n : ℕ) (lo : 200000 < n) (hi : n < 2^24) :
    let B := (Icc 1 n).image fun i => i * prime i
    n-2 ∈ B+B+B ∨ n-6 ∈ B+B+B ∨ n-15 ∈ B+B+B := by
  intro B
  let L := ((List.range 12000).filter fun p => decide (Nat.Prime p)).map
    fun p => (Nat.count Nat.Prime p + 1)*p
  let step (x : ℕ) := L.foldr (fun w r => (x <<< w) ||| r) 0
  let T := step (step (step 1))
  let cover := (T <<< 2) ||| (T <<< 6) ||| (T <<< 15) ||| (2^200001-1)
  have good {w : ℕ} (m : w ∈ L) : w ∈ B := by
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,hp⟩ := List.mem_filter.mp mp
    have pr : p.Prime := of_decide_eq_true hp
    have b := List.mem_range.mp u
    have t : Nat.count Nat.Prime p ≤ p := Nat.count_le _
    refine mem_image.mpr ⟨Nat.count Nat.Prime p + 1,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    simp [prime,Nat.nth_count pr]
  have inv {x : ℕ} (hx : T.testBit x = true) : x ∈ B+B+B := by
    obtain ⟨a,f,la,pa⟩ := decode L (step (step 1)) x hx
    obtain ⟨b,g,lb,pb⟩ := decode L (step 1) _ pa
    obtain ⟨c,r,lc,pc⟩ := decode L 1 _ pb
    have e : x-a-b-c = 0 := by
      have t : ((2:ℕ)^0).testBit (x-a-b-c) = true := pc
      rw [Nat.testBit_two_pow] at t
      exact (of_decide_eq_true t).symm
    have ab : a+b ∈ B+B := mem_add.mpr ⟨_,good f,_,good g,rfl⟩
    exact mem_add.mpr ⟨_,ab,_,good r,by omega⟩
  change cover % (2^(2^24)) = 2^(2^24)-1 at h
  have extract (z b : ℕ) (e : z % 2^b = 2^b-1) (l : n < b) : z.testBit n = true := by
    have t := congrArg (fun x : ℕ => x.testBit n) e
    change (z % 2^b).testBit n = (2^b-1).testBit n at t
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,decide_eq_true l,Bool.true_and] at t
    exact t
  have t := extract cover _ h hi
  have unpack (a b : ℕ) (l : b ≤ n)
      (e : ((a <<< 2) ||| (a <<< 6) ||| (a <<< 15) ||| (2^b-1)).testBit n = true) :
      a.testBit (n-2) = true ∨ a.testBit (n-6) = true ∨ a.testBit (n-15) = true := by
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at e
    rcases e with ((f|f)|f)|f
    · exact Or.inl (shifted f).2
    · exact Or.inr (Or.inl (shifted f).2)
    · exact Or.inr (Or.inr (shifted f).2)
    · omega
  exact (unpack T 200001 lo t).imp inv (Or.imp inv inv)

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a387991_R1.H2 := by
  intro hcount hexc hbits n hn
  let W (i : ℕ) := i * prime i
  let A := ((Icc 1 n).image W).filter fun x => 4*x ≤ n
  let s := Nat.log 2 n / 16
  let b (k d : ℕ) := max 1 (2^k / (d*s))
  let M := b s 2048 * b (2*s) 512 * b (4*s) 128 * b (8*s) 32
  let B := (Icc 1 n).image W
  let E := (Icc (n-n/4) n) \ (B+B+B)
  apply put_in_order W n n
  change n ∈ B+B+B+B
  have finish (x : ℕ) (hx : x ∈ B) (l : x ≤ n) (t : n-x ∈ B+B+B) :
      n ∈ B+B+B+B := mem_add.mpr ⟨_,t,x,hx,Nat.sub_add_cancel l⟩
  by_cases big : 2^24 ≤ n
  · by_contra bad
    have small : (E+E+E+E).card < M := hexc n big
    have large : M ≤ (A+A+A+A).card := hcount n (by omega)
    apply small.not_ge
    refine large.trans (reflected (n := n) ?_)
    intro x m
    obtain ⟨u,t⟩ := mem_filter.mp m
    exact ⟨t,mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      fun f => bad (finish x u (by omega) f)⟩⟩
  · have a (i : ℕ) (l : 1 ≤ i) (r : i ≤ n) : W i ∈ B :=
      mem_image.mpr ⟨_,mem_Icc.mpr ⟨l,r⟩,rfl⟩
    rcases finite_transfer hbits n hn (by omega) with f|f|f
    · apply finish 2 _ (by omega) f
      simpa [W,prime,Nat.nth_prime_zero_eq_two] using a 1 le_rfl (by omega)
    · apply finish 6 _ (by omega) f
      simpa [W,prime,Nat.nth_prime_one_eq_three] using a 2 (by decide) (by omega)
    · apply finish 15 _ (by omega) f
      simpa [W,prime,Nat.nth_prime_two_eq_five] using a 3 (by decide) (by omega)

end OMA.R_oeis_a387991_R1_H2_R2

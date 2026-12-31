import OMAReductions.R_oeis_a401895_R1_H3_R3

-- Credit: @mikkolaaks0
-- Source: https://oeis.org/A401895
-- Source: reductions/oeis-a401895.R1.H3.R3.lean by @intellicoins1,
-- PR #151069, following the endpoint constraints by @yantisj2.
-- The flag, prefix and convolution calculations below adapt those proofs.
-- The problem wiki records the obstruction to any absolute coefficient
-- bound, and an exclusion up to r = 180000 via distinct differences.

/-!
At a first gap r in a unique sum representation, the later representation
counts can be unbounded as r varies. They are at most log₂ r. Compress
at the first nonzero digit of the opposite summand. A partial terminal
block costs at most one representation, while the length at least halves.

The two-sided decimal test forces a first gap exactly at the departure.
The high product then requires a large tail coefficient. For the last
exit 771 and 004 we also use the fourth digit of the low product.
The three earlier exits need a coefficient of at least 15084, and
the three deeper ones need at least 923. These lower bounds are on
the size of an obstruction. The two unbounded cases remain open.
-/

namespace OMA.R_oeis_a401895_R1_H3_R3_H1_R1

/-- Width one and two departures after at least 2^15084 pure blocks. -/
def H1 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 2^15084 ≤ r → 6*(r+1) ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    Nat.ofDigits 10 s % 10 = 7 → Nat.ofDigits 10 s.reverse % 10 = 8 →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
        ([(1,1,4),(2,1,81),(2,71,4)] : List (ℕ×ℕ×ℕ)) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

/-- Width three departures after at least 2^923 pure blocks. -/
def H2 : Prop := ∀ (s : List ℕ) (r k : ℕ),
    (∀ d ∈ s, d < 10) → 2^923 ≤ r → 6*(r+1) ≤ s.length →
    s.length % 297 ∈ ([0,66,165,264] : List ℕ) →
    Nat.ofDigits 10 s % 10 = 7 → Nat.ofDigits 10 s.reverse % 10 = 8 →
    (∀ i < r,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000)) →
    (k, Nat.ofDigits 10 ((((s.drop (6*r)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*r)).take 6).take k).reverse)) ∈
        ([(3,1,854),(3,701,81),(3,771,4)] : List (ℕ×ℕ×ℕ)) →
    3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 ≠ 2 * 10^(2*s.length)

open Finset
open OMA.R_oeis_a401895_R1_H3_R3

/-- Clearing denominators keeps both the geometric correction and the
quadratic term in the endpoint test. W = 10^(6r), p and q are the upper
endpoints of the next blocks, in millionths. -/
lemma deficit (W u v p q M : ℤ)
    (w : 1000000 ≤ W) (mp : 0 ≤ M) (xp : 0 ≤ p) (yp : 0 ≤ q)
    (uv : 3 * 1000000 * u * v ≤
      2 * 1000000 * W^2 - 2 * 1000000 * W + 2 * M * (W-1))
    (us : 999999*u ≤ 777000*W) (vs : 999999*v ≤ 858000*W)
    (gap : 4000*(2574*p + 2331*q) + 3*999999 < 8*(1000000-M)*999999)
    (high : 2*(1000000*W)^2 ≤ 3*(1000000*u+p)*(1000000*v+q)) : False := by
  have pq : p+q ≤ 1000000 := by omega
  have cross : 4*p*q ≤ 1000000*W := by
    nlinarith only [sq_nonneg (p-q),
      mul_self_le_mul_self (add_nonneg xp yp) pq, w]
  have vw := mul_le_mul_of_nonneg_right vs xp
  have uw := mul_le_mul_of_nonneg_right us yp
  have mg := mul_lt_mul_of_pos_right gap (show 0 < W by omega)
  linarith only [high, uv, mp, vw, uw, mg, cross]

/- A gap at r followed by coefficients at most M leaves a fixed
shortfall in the product. The reversed convolution calculation follows
@intellicoins1's arithmetic_port in the parent reduction. -/
set_option maxHeartbeats 1300000 in
lemma tail_bound (r : ℕ) (a b : ℕ → ℤ)
    (ha : ∀ i < r, a i ≤ 1) (hb : ∀ i < r, b i ≤ 1)
    (M : ℤ)
    (ones : ∀ k < r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2)=1)
    (empty : (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2)=0)
    (cap : ∀ k > r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2) ≤ M)
    (u v : ℤ)
    (hu : u=777000*(∑ i ∈ range r, a i*(1000000:ℤ)^(r-1-i)))
    (hv : v=858000*(∑ i ∈ range r, b i*(1000000:ℤ)^(r-1-i))) :
    let W := (1000000:ℤ)^r
    3 * 1000000 * u * v ≤ 2 * 1000000 * W^2 - 2 * 1000000 * W + 2 * M * (W-1) ∧
    999999*u ≤ 777000*W ∧ 999999*v ≤ 858000*W := by
  let B : ℤ := 1000000
  let hf (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
    ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2
  let upper (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^(r-1-i)
  have reversed_product (r : ℕ) (a b : ℕ → ℤ) :
      (∑ k ∈ range (2*r+1), hf r a b k * B^(2*r-k)) =
        B^2 * upper r a * upper r b := by
    let S := range r ×ˢ range r
    have fib := sum_fiberwise_of_maps_to (s:=S) (t:=range (2*r+1))
      (g:=fun p : ℕ×ℕ => p.1+p.2)
      (by intro p hp; simp only [S, mem_product, mem_range] at hp ⊢; omega)
      (fun p : ℕ×ℕ => a p.1*b p.2*B^(2*r-(p.1+p.2)))
    calc
      _ = ∑ k ∈ range (2*r+1), ∑ p ∈ S.filter (fun p : ℕ×ℕ => p.1+p.2=k),
        a p.1*b p.2*B^(2*r-(p.1+p.2)) := by
          apply sum_congr rfl
          intro k hk
          dsimp only [hf]
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          rw [(mem_filter.mp hp).2]
      _ = ∑ p ∈ S, a p.1*b p.2*B^(2*r-(p.1+p.2)) := fib
      _ = _ := by
        simp only [S, sum_product, upper, mul_sum, sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        have iBound := mem_range.mp hi
        have jBound := mem_range.mp hj
        rw [show 2*r-(j+i) = 2+(r-1-j)+(r-1-i) by omega, pow_add, pow_add]
        ring

  have geometric (r : ℕ) : (B-1)* (∑ i ∈ range r, B^i) = B^r-1 := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring

  let S := ∑ k ∈ range r, B^k
  have geom : (B-1)*S = B^r-1 := geometric r
  have lead (f : ℕ → ℤ) (hf : ∀ i < r, f i ≤ 1) : upper r f ≤ S := by
    unfold S upper
    rw [← sum_range_reflect (fun k => B^k) r]
    apply sum_le_sum
    intro i hi
    exact mul_le_of_le_one_left (by positivity) (hf i (mem_range.mp hi))
  have prefixSum : (∑ k ∈ range r, hf r a b k * B^(2*r-k)) = B^r*B*S := by
    unfold S
    rw [← sum_range_reflect (fun k => B^k) r, mul_sum]
    apply sum_congr rfl
    intro k hk
    have := mem_range.mp hk
    rw [show hf r a b k = 1 from ones k this, one_mul,
        show 2*r-k = (r+1)+(r-1-k) by omega,pow_add,pow_succ]
  have rest : (∑ i ∈ range r, hf r a b (r+1+i) * B^(2*r-(r+1+i))) ≤ M*S := by
    unfold S
    rw [← sum_range_reflect (fun k => B^k) r, mul_sum]
    apply sum_le_sum
    intro i hi
    rw [show 2*r-(r+1+i)=r-1-i by omega]
    exact mul_le_mul_of_nonneg_right (cap _ (by omega)) (by positivity)
  have both := reversed_product r a b
  conv_lhs at both =>
    arg 1
    rw [show 2*r+1 = r+1+r by omega]
  rw [sum_range_add, sum_range_succ, prefixSum, show hf r a b r = 0 from empty,
    zero_mul, add_zero] at both
  have up : B^2*upper r a*upper r b ≤ B^r*B*S+M*S := by
    rw [← both]
    exact add_le_add le_rfl rest
  have fixed := mul_le_mul_of_nonneg_left up (by norm_num [B] : 0 ≤ 2*(B-1))
  have prefixGeom := congrArg (fun z : ℤ => 2*B*B^r*z) geom
  have tailGeom := congrArg (fun z : ℤ => 2*M*z) geom
  rw [hu,hv]
  dsimp only
  constructor
  · norm_num only [upper,B] at fixed prefixGeom tailGeom ⊢
    linarith only [fixed,prefixGeom,tailGeom]
  · have x := lead a ha
    have y := lead b hb
    norm_num only [upper,B] at geom x y ⊢
    constructor <;> linarith only [geom,x,y]

namespace Tile

private theorem spacing {m x y : ℕ} (hx : m ∣ x) (hy : m ∣ y) (lt : x < y) :
    x + m ≤ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  have h : i + 1 ≤ j := Nat.lt_of_mul_lt_mul_left lt
  simpa only [Nat.mul_add, Nat.mul_one] using Nat.mul_le_mul_left m h

private theorem decomp (m x : ℕ) : m * (x / m) + x % m = x := by
  rw [Nat.add_comm, Nat.mod_add_div]

/- A complete block either belongs to A in its entirety, or it is covered
by shifting an earlier A-block by one fixed positive element of B. -/
private theorem regular {r m : ℕ} {A B : Finset ℕ}
    (cover : ∀ n < r, ∃ a ∈ A, ∃ b ∈ B, a + b = n)
    (unique : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
      a+b=c+d → a+b≤r → a=c)
    (hm : 0 < m) (hmB : m ∈ B) (h0 : 0 ∈ B)
    (initial : ∀ i < m, i ∈ A) :
    ∀ p : ℕ, m ∣ p → p + m ≤ r →
      (∀ i < m, p+i ∈ B → i = 0) ∧ (∀ i < m, p+i ∈ A ↔ p ∈ A) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp full
    have hA := initial 0 hm
    have earlier (b : ℕ) (hb : b ∈ B) (lt : b < p) : m ∣ b := by
      have e := decomp m b
      have hs : m * (b / m) < p := by omega
      have hd : m ∣ m * (b / m) := dvd_mul_right _ _
      have hl := spacing hd hp hs
      have hz := (ih _ hs hd (by omega)).1 (b % m) (Nat.mod_lt b hm) (by rwa [e])
      exact Nat.dvd_of_mod_eq_zero hz
    by_cases pa : p ∈ A
    · have nb (i : ℕ) (hi : i < m) (bi : p+i ∈ B) : i = 0 := by
        by_contra hn
        have eq := unique p pa m hmB (m-i) (initial _ (by omega))
          (p+i) bi (by omega) full
        have hp' : 0 < p := by omega
        have := Nat.le_of_dvd hp' hp
        omega
      refine ⟨nb, ?_⟩
      intro i hi
      refine ⟨fun _ => pa, fun _ => ?_⟩
      obtain ⟨a,ha,b,hb,e⟩ := cover (p+i) (by omega)
      by_cases bz : b = 0
      · rwa [← e, bz, Nat.add_zero]
      have bp : b < p := by
        by_contra hn
        have hz := nb (b-p) (by omega) (by rwa [show p + (b-p) = b by omega])
        have bp' : b = p := by omega
        have := unique p pa 0 h0 0 hA b hb (by omega) (by omega)
        omega
      have bd := earlier b hb bp
      have sub : p-b+b=p := by omega
      have md : m ∣ p-b := (Nat.dvd_add_left bd).mp (by rwa [sub])
      have lt : p-b < p := by omega
      have ax := (ih _ lt md (by omega)).2 i hi
      have hax : p-b ∈ A := ax.mp (by rwa [show p-b+i = a by omega])
      have := unique (p-b) hax b hb p pa 0 h0 (by omega) (by omega)
      omega
    · obtain ⟨a,ha,b,hb,e⟩ := cover p (by omega)
      have bp : 0 < b := by
        by_contra hn
        exact pa ((show a=p by omega) ▸ ha)
      have liftA (i : ℕ) (hi : i < m) : a+i ∈ A := by
        by_cases az : a = 0
        · simpa only [az, Nat.zero_add] using initial i hi
        have bd := earlier b hb (by omega)
        have md : m ∣ a := (Nat.dvd_add_left bd).mp (by rwa [e])
        exact ((ih a (by omega) md (by omega)).2 i hi).mpr ha
      constructor
      · intro i hi bi
        have := unique (a+i) (liftA i hi) b hb 0 hA (p+i) bi (by omega) (by omega)
        omega
      · intro i hi
        refine ⟨fun ai => ?_, fun hpa => (pa hpa).elim⟩
        have := unique (a+i) (liftA i hi) b hb (p+i) ai 0 h0 (by omega) (by omega)
        omega

private theorem oriented {r : ℕ} (hr : 0 < r)
    (ih : ∀ q < r, 0 < q → ∀ (A B : Finset ℕ),
      (∀ a ∈ A, a < q) → (∀ b ∈ B, b < q) →
      (∀ n < q, ∃ a ∈ A, ∃ b ∈ B, a + b = n) →
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a+b=c+d → a+b≤q → a=c) →
      (∀ a ∈ A, ∀ b ∈ B, a+b ≠ q) →
      ∀ (t : ℕ), q ≤ t → ∀ (T : Finset ℕ),
      (∀ b ∈ T, b ∈ B ∧ ∃ a ∈ A, a+b=t) → 2^T.card ≤ q)
    (A B : Finset ℕ) (left : ∀ a ∈ A, a < r) (right : ∀ b ∈ B, b < r)
    (cover : ∀ n < r, ∃ a ∈ A, ∃ b ∈ B, a + b = n)
    (unique : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B,
      a+b=c+d → a+b≤r → a=c)
    (hole : ∀ a ∈ A, ∀ b ∈ B, a+b ≠ r) (one : 1 ∉ B)
    (t : ℕ) (ht : r ≤ t) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b ∈ B ∧ ∃ a ∈ A, a+b=t) : 2^T.card ≤ r := by
  obtain ⟨u,hu,v,hv,uv⟩ := cover 0 hr
  have h0 : 0 ∈ B := (show v = 0 by omega) ▸ hv
  by_cases pos : (B.erase 0).Nonempty
  case neg =>
    have empty : T = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b bt
      obtain ⟨bb,a,aa,e⟩ := hT b bt
      have := left a aa
      exact pos ⟨b,Finset.mem_erase.mpr ⟨by omega,bb⟩⟩
    simpa [empty] using (show 1 ≤ r by omega)
  let m := (B.erase 0).min' pos
  have hm0 : m ≠ 0 ∧ m ∈ B := Finset.mem_erase.mp ((B.erase 0).min'_mem pos)
  have hm : 0 < m := Nat.pos_of_ne_zero hm0.1
  have hm1 : 1 < m := by
    have : m ≠ 1 := fun e => one (e ▸ hm0.2)
    omega
  have mr := right _ hm0.2
  have initial (i : ℕ) (hi : i < m) : i ∈ A := by
    obtain ⟨a,ha,b,hb,e⟩ := cover i (by omega)
    have bz : b = 0 := by
      by_contra ne
      have : m ≤ b := Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨ne,hb⟩)
      omega
    rwa [← e, bz, Nat.add_zero]
  have blocks := regular cover unique hm hm0.2 h0 initial
  let q := r / m
  have hq : 0 < q := Nat.div_pos mr.le hm
  have qlt : q < r := Nat.div_lt_self hr hm1
  have er : m*q + r%m = r := decomp m r
  have rem := Nat.mod_lt r hm
  have small (i : ℕ) (hi : i < q) : m*i + m ≤ r := by
    have hle := Nat.mul_le_mul_left m (show i+1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    omega
  have grid (b : ℕ) (hb : b ∈ B) : m*(b/m) = b ∧ b/m < q := by
    have br := right _ hb
    have full : b + m ≤ r := by
      by_contra no
      exact hole (r-b) (initial _ (by omega)) b hb (by omega)
    have eb := decomp m b
    have z := (blocks (m*(b/m)) (dvd_mul_right _ _) (by omega)).1
      (b%m) (Nat.mod_lt b hm) (by rwa [eb])
    refine ⟨by omega, ?_⟩
    by_contra no
    have := Nat.mul_le_mul_left m (show q ≤ b/m by omega)
    omega
  let U := (Finset.range q).filter fun i => m*i ∈ A
  let V := (Finset.range q).filter fun i => m*i ∈ B
  have uiff (i : ℕ) : i ∈ U ↔ i < q ∧ m*i ∈ A := by simp [U]
  have viff (j : ℕ) : j ∈ V ↔ j < q ∧ m*j ∈ B := by simp [V]
  have short : ∀ k < q, ∃ i ∈ U, ∃ j ∈ V, i + j = k := by
      intro k hk
      have := small k hk
      obtain ⟨a,ha,b,hb,e⟩ := cover (m*k) (by omega)
      obtain ⟨eb,hj⟩ := grid b hb
      have ad : m ∣ a := (Nat.dvd_add_left (show m ∣ b from ⟨b/m,eb.symm⟩)).mp
        (by rw [e]; exact dvd_mul_right _ _)
      have ea := Nat.mul_div_cancel' ad
      have sum : a/m + b/m = k := by
        apply Nat.eq_of_mul_eq_mul_left hm
        rwa [Nat.mul_add, ea, eb]
      have ai : a/m < q :=
        lt_of_le_of_lt (Nat.le_add_right (a/m) (b/m)) (show a/m + b/m < q by rw [sum]; exact hk)
      exact ⟨a/m,(uiff (a/m)).mpr ⟨ai,by rwa [ea]⟩,
        b/m,(viff (b/m)).mpr ⟨hj,by rwa [eb]⟩,sum⟩
  have unq : ∀ i ∈ U, ∀ j ∈ V, ∀ k ∈ U, ∀ l ∈ V,
      i+j=k+l → i+j≤q → i=k := by
      intro i hi j hj k hk l hl eq le
      have mq := Nat.mul_le_mul_left m le
      rw [Nat.mul_add] at mq
      apply Nat.eq_of_mul_eq_mul_left hm
      exact unique _ ((uiff _).mp hi).2 _ ((viff _).mp hj).2
        _ ((uiff _).mp hk).2 _ ((viff _).mp hl).2
        (by rw [← Nat.mul_add, ← Nat.mul_add, eq]) (by omega)
  have absent : ∀ i ∈ U, ∀ j ∈ V, i+j ≠ q := by
      intro i hi j hj eq
      obtain ⟨iq,ia⟩ := (uiff _).mp hi
      have lifted := ((blocks (m*i) (dvd_mul_right _ _) (small i iq)).2
        (r%m) rem).mpr ia
      have eq' : m*i + m*j = m*q := by rw [← Nat.mul_add,eq]
      exact hole _ lifted _ ((viff _).mp hj).2 (by omega)
  /- All right summands lie on the grid. A fixed sum determines the
  left block index from the right one. At most one index can come from
  the last, possibly incomplete, block of A. -/
  let w := t / m
  have qw : q ≤ w := Nat.div_le_div_right ht
  let J := T.image (fun b => b / m)
  have size : J.card = T.card := by
    apply Finset.card_image_of_injOn
    intro b hb c hc eq
    have eb := (grid b (hT b hb).1).1
    have ec := (grid c (hT c hc).1).1
    change b / m = c / m at eq
    rw [eq] at eb
    omega
  have liftJ : ∀ j ∈ J.erase (w-q), j ∈ V ∧ ∃ i ∈ U, i+j=w := by
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨b,bt,rfl⟩ := Finset.mem_image.mp mem
    obtain ⟨bb,a,aa,e⟩ := hT b bt
    obtain ⟨eb,bq⟩ := grid b bb
    have ar := left _ aa
    have aq : a/m ≤ q := Nat.div_le_div_right ar.le
    have sum : a/m + b/m = w := by
      have f : a + m*(b/m) = t := by rwa [eb]
      dsimp only [w]
      rw [← f, Nat.add_mul_div_left _ _ hm]
    have lt : a/m < q := by omega
    have ai := ((blocks (m*(a/m)) (dvd_mul_right _ _) (small _ lt)).2
      (a%m) (Nat.mod_lt a hm)).mp (by rwa [decomp])
    exact ⟨(viff _).mpr ⟨bq,by rwa [eb]⟩, a/m, (uiff _).mpr ⟨lt,ai⟩,sum⟩
  have inductionBound := ih q qlt hq U V
    (fun i e => ((uiff i).mp e).1) (fun j e => ((viff j).mp e).1)
    short unq absent w qw _ liftJ
  have pred : J.card - 1 ≤ (J.erase (w-q)).card := Finset.pred_card_le_card_erase
  calc
    2^T.card ≤ 2^((J.erase (w-q)).card + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^(J.erase (w-q)).card * 2 := pow_succ _ _
    _ ≤ q*2 := Nat.mul_le_mul_right _ inductionBound
    _ ≤ m*q := by rw [Nat.mul_comm q 2]; exact Nat.mul_le_mul_right q hm1
    _ ≤ r := by omega

theorem dyadic {r : ℕ} (hr : 0 < r) (A B : Finset ℕ) (ha : ∀ a ∈ A, a < r)
    (hb : ∀ b ∈ B, b < r) (cov : ∀ n < r, ∃ a ∈ A, ∃ b ∈ B, a + b = n)
    (uni : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a+b=c+d → a+b≤r → a=c)
    (gap : ∀ a ∈ A, ∀ b ∈ B, a+b ≠ r) (t : ℕ) (ht : r < t) (T : Finset ℕ)
    (hT : ∀ b ∈ T, b ∈ B ∧ ∃ a ∈ A, a+b=t) : 2^T.card ≤ r := by
  suffices all : ∀ n : ℕ, 0 < n → ∀ (A B : Finset ℕ),
      (∀ a ∈ A, a < n) → (∀ b ∈ B, b < n) →
      (∀ i < n, ∃ a ∈ A, ∃ b ∈ B, a + b = i) →
      (∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ A, ∀ d ∈ B, a+b=c+d → a+b≤n → a=c) →
      (∀ a ∈ A, ∀ b ∈ B, a+b ≠ n) →
      ∀ (t : ℕ), n ≤ t → ∀ (T : Finset ℕ),
      (∀ b ∈ T, b ∈ B ∧ ∃ a ∈ A, a+b=t) → 2^T.card ≤ n from
    all r hr A B ha hb cov uni gap t ht.le T hT
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn X Y left right cover unique hole z hz S hS
    by_cases one : 1 ∈ Y
    · have other : 1 ∉ X := by
        intro hx
        obtain ⟨a,aa,b,bb,e⟩ := cover 0 hn
        have := unique 1 hx b bb a aa 1 one (by omega) (by omega)
        omega
      have swapCover : ∀ i < n, ∃ b ∈ Y, ∃ a ∈ X, b+a=i := by
          intro i hi
          obtain ⟨a,aa,b,bb,e⟩ := cover i hi
          exact ⟨b,bb,a,aa,by omega⟩
      have swapUnique : ∀ b ∈ Y, ∀ a ∈ X, ∀ d ∈ Y, ∀ c ∈ X,
          b+a=d+c → b+a≤n → b=d := by
          intro b bb a aa d dd c cc eq le
          have := unique a aa b bb c cc d dd (by omega) (by omega)
          omega
      have swapHole : ∀ b ∈ Y, ∀ a ∈ X, b+a ≠ n := by
          intro b bb a aa e
          exact hole a aa b bb (by omega)
      have hs : (S.image (fun b => z-b)).card = S.card := by
        apply Finset.card_image_of_injOn
        intro b hb c hc eq
        have lb := right _ (hS b hb).1
        have lc := right _ (hS c hc).1
        change z-b = z-c at eq
        omega
      rw [← hs]
      apply oriented hn ih Y X right left swapCover swapUnique swapHole other z hz
      intro i hi
      obtain ⟨b,hb',rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨bb,a,aa,e⟩ := hS b hb'
      exact ⟨by rwa [show z-b = a by omega], b,bb,by omega⟩
    · exact oriented hn ih X Y left right cover unique hole one z hz S hS

end Tile

/- Transfer the sharp mixed-radix estimate from the set of occupied
block positions to the coefficients of the product. -/
set_option maxHeartbeats 850000 in
lemma coefficient_bound (r : ℕ) (hr : 0 < r) (a b : ℕ → ℤ)
    (ha : ∀ i, a i = 0 ∨ a i = 1) (hb : ∀ i, b i = 0 ∨ b i = 1)
    (ones : ∀ k < r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2)=1)
    (empty : (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=r), a p.1*b p.2)=0)
    (e : ℕ) (small : r < 2^(e+1)) :
    ∀ k > r, (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2) ≤ (e:ℤ) := by
  let A := (range r).filter fun i => a i = 1
  let B := (range r).filter fun i => b i = 1
  let pairs (n : ℕ) := (A ×ˢ B).filter fun p => p.1+p.2=n
  have pm (x y n : ℕ) : (x,y) ∈ pairs n ↔ (x ∈ A ∧ y ∈ B) ∧ x+y=n := by
    simp only [pairs,mem_filter,mem_product]
  have count (n : ℕ) :
      (∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=n), a p.1*b p.2) =
      ((pairs n).card : ℤ) := by
    let F := (range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=n
    have eq : pairs n = F.filter fun p => a p.1 = 1 ∧ b p.2 = 1 := by
      ext ⟨i,j⟩
      simp only [F,pairs,A,B,mem_filter,mem_product]
      tauto
    rw [eq,← sum_boole]
    apply sum_congr rfl
    intro p hp
    rcases ha p.1 with h|h <;> rcases hb p.2 with i|i <;> simp [h,i]
  have prev (n : ℕ) (hn : n < r) : (pairs n).card = 1 := by
    have h := ones n hn
    rw [count] at h
    exact_mod_cast h
  have nil : (pairs r).card = 0 := by
    rw [count] at empty
    exact_mod_cast empty
  have cov (n : ℕ) (hn : n < r) : ∃ x ∈ A, ∃ y ∈ B, x+y=n := by
    obtain ⟨⟨x,y⟩,hp⟩ := card_pos.mp (show 0 < (pairs n).card by rw [prev n hn]; decide)
    obtain ⟨⟨ax,by'⟩,eq⟩ := (pm x y n).mp hp
    exact ⟨x,ax,y,by',eq⟩
  have gap (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ B) : x+y ≠ r := by
    intro h
    have pos := card_pos.mpr (show (pairs r).Nonempty from ⟨(x,y),(pm x y r).mpr ⟨⟨hx,hy⟩,h⟩⟩)
    omega
  have uni (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ B)
      (z : ℕ) (hz : z ∈ A) (w : ℕ) (hw : w ∈ B)
      (eq : x+y=z+w) (le : x+y ≤ r) : x=z := by
    have ne := gap x hx y hy
    have h := card_le_one.mp (prev (x+y) (by omega)).le
    exact congrArg Prod.fst (h (x,y) ((pm _ _ _).mpr ⟨⟨hx,hy⟩, rfl⟩)
      (z,w) ((pm _ _ _).mpr ⟨⟨hz,hw⟩,eq.symm⟩))
  intro t ht
  rw [count]
  have inj : (Finset.image Prod.snd (pairs t)).card = (pairs t).card := by
    apply card_image_iff.mpr
    rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw e
    change y=w at e
    have h₁ := ((pm x y t).mp hxy).2
    have h₂ := ((pm z w t).mp hzw).2
    exact Prod.ext (show x=z by omega) e
  have h := Tile.dyadic hr A B
    (fun _ hx => mem_range.mp (mem_filter.mp hx).1)
    (fun _ hx => mem_range.mp (mem_filter.mp hx).1)
    cov uni gap t ht ((pairs t).image Prod.snd) (by
      intro y hy
      obtain ⟨⟨x,z⟩,hp,hz⟩ := mem_image.mp hy
      change z=y at hz
      subst y
      obtain ⟨⟨ax,bz⟩,eq⟩ := (pm x z t).mp hp
      exact ⟨bz,x,ax,eq⟩)
  rw [inj] at h
  have c : (pairs t).card ≤ e := by
    by_contra hn
    exact (not_le_of_gt small) (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show e+1 ≤ (pairs t).card by omega)) h)
  exact_mod_cast c

lemma head_bounds (xs ys : List ℕ) (k : ℕ) (lx : xs.length = 6) (ly : ys.length = 6)
    (sx : ∀ a ∈ xs, a < 10) (sy : ∀ a ∈ ys, a < 10)
    (heads : (k, Nat.ofDigits 10 (xs.take k).reverse, Nat.ofDigits 10 (ys.take k).reverse) ∈
      ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ×ℕ×ℕ)))
    (H : ℤ) (casesH : H = 0 ∨ H = 1)
    (cong : (1000000 : ℤ) ∣ (2574 : ℤ) * (Nat.ofDigits 10 xs : ℕ) +
      (2331 : ℤ) * (Nat.ofDigits 10 ys : ℕ) + (2 : ℤ) * (1-H))
    (bd : (2574 : ℤ) * (Nat.ofDigits 10 xs.reverse : ℕ) +
      (2331 : ℤ) * (Nat.ofDigits 10 ys.reverse : ℕ) ≤
      (if H = 0 then (2000000000 : ℤ) else 2000)) :
    H = 0 ∧ 2574 * (Nat.ofDigits 10 xs.reverse + 1 : ℕ) +
      2331 * (Nat.ofDigits 10 ys.reverse + 1 : ℕ) ≤ 1998153000 ∧
      (k ≤ 2 → 2574 * (Nat.ofDigits 10 xs.reverse + 1 : ℕ) +
        2331 * (Nat.ofDigits 10 ys.reverse + 1 : ℕ) ≤ 1969830000) := by
  have six (s : List ℕ) (h : s.length = 6) :
      ∃ a b c d e f : ℕ, s = [a,b,c,d,e,f] := by
    obtain _ | ⟨a,s⟩ := s
    · simp at h
    obtain _ | ⟨b,s⟩ := s
    · simp at h
    obtain _ | ⟨c,s⟩ := s
    · simp at h
    obtain _ | ⟨d,s⟩ := s
    · simp at h
    obtain _ | ⟨e,s⟩ := s
    · simp at h
    obtain _ | ⟨f,s⟩ := s
    · simp at h
    cases s with
    | nil => exact ⟨a,b,c,d,e,f,rfl⟩
    | cons => simp at h
  obtain ⟨x₀,x₁,x₂,c,x₄,x₅,rfl⟩ := six xs lx
  obtain ⟨y₀,y₁,y₂,d,y₄,y₅,rfl⟩ := six ys ly
  clear lx ly
  simp at sx sy
  simp [List.reverse_cons, Nat.ofDigits_cons] at bd ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at heads
  rcases heads with ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ |
    ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩ | ⟨rfl,hx,hy⟩
  all_goals
    simp [List.reverse_cons, Nat.ofDigits_cons] at hx hy
    have hH : H = 0 := by
      clear cong
      rcases casesH with h | h
      · exact h
      rw [if_neg (by omega : H ≠ 0)] at bd
      omega
    clear casesH bd
    refine ⟨hH, ?_⟩
  · clear cong
    omega
  · clear cong
    omega
  · clear cong
    omega
  · clear cong
    omega
  · clear cong
    omega
  · have digits : x₀ = 7 ∧ x₁ = 7 ∧ x₂ = 1 ∧ y₀ = 0 ∧ y₁ = 0 ∧ y₂ = 4 := by
      clear cong
      omega
    rcases digits with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    clear hx hy
    -- The reversed prefixes are 177 and 400.  Their carry is 1388.
    have fourth : ∃ q : ℤ, 1388 + 4 * (c : ℤ) + (d : ℤ) = 10 * q := by
      obtain ⟨z,hz⟩ := cong
      simp [Nat.ofDigits_cons, hH] at hz
      refine ⟨100*z - 257*(c : ℤ) - 233*(d : ℤ) -
        2574*((x₄ : ℤ) + 10*x₅) - 2331*((y₄ : ℤ) + 10*y₅), ?_⟩
      omega
    clear cong
    have cap : c ≤ 6 ∨ (c = 7 ∧ d = 4) ∨ (c = 8 ∧ d = 0) ∨ (c = 9 ∧ d = 6) := by
      obtain ⟨q,hq⟩ := fourth
      by_cases hc : c ≤ 6
      · exact Or.inl hc
      have casesC : c = 7 ∨ c = 8 ∨ c = 9 := by omega
      rcases casesC with rfl | rfl | rfl <;> omega
    clear fourth
    rcases cap with h | h | h | h <;> omega

/- Extract the coefficient invariant from the parent arithmetic lemma,
now *given* all pure blocks. Stop at the departure and retain its carry,
the geometric product test and the full coefficient data. -/
set_option maxHeartbeats 2600000 in
lemma large_gap (s : List ℕ) (R k : ℕ)
    (small : ∀ d ∈ s, d < 10) (rp : 0 < R) (sizeR : 6*(R+1) ≤ s.length)
    (h7 : Nat.ofDigits 10 s % 10 = 7) (h8 : Nat.ofDigits 10 s.reverse % 10 = 8)
    (pure : ∀ i < R,
      (Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.drop (6*i)).take 6).reverse) = 777000) ∧
      (Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 0 ∨
       Nat.ofDigits 10 (((s.reverse.drop (6*i)).take 6).reverse) = 858000))
    (heads : (k, Nat.ofDigits 10 ((((s.drop (6*R)).take 6).take k).reverse),
        Nat.ofDigits 10 ((((s.reverse.drop (6*R)).take 6).take k).reverse)) ∈
        ([(1,1,4),(2,1,81),(2,71,4),(3,1,854),(3,701,81),(3,771,4)] : List (ℕ×ℕ×ℕ)))
    (product : 3 * Nat.ofDigits 10 s.reverse * Nat.ofDigits 10 s + 2 = 2 * 10^(2*s.length)) :
    2^923 ≤ R ∧ (k ≤ 2 → 2^15084 ≤ R) := by
  have hs : 6 ≤ s.length := by omega
  let m := s.length/6
  let x := fun i => ((s.drop (6*i)).take 6).reverse
  let y := fun i => ((s.reverse.drop (6*i)).take 6).reverse
  let v := fun w : List ℕ => ((Nat.ofDigits (10:ℕ) w : ℕ) : ℤ)
  have size (r : ℕ) (hr : r ≤ m) : 6*r ≤ s.length := by dsimp [m] at hr; omega
  have len (i : ℕ) (h : i < m) : (x i).length = 6 ∧ (y i).length = 6 := by
    have length := size (i+1) (by omega)
    simp only [x,y,List.length_reverse,List.length_take,List.length_drop]
    omega
  have valid (i : ℕ) (_ : i < m) :
      (∀ d ∈ x i, d < 10) ∧ (∀ d ∈ y i, d < 10) := by
    constructor
    · intro d hd
      exact small d (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd)))
    · intro d hd
      exact small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_reverse.mp hd))))
  have rev (z : List ℕ) (hz : z.length=6) (sz : ∀ d ∈ z,d < 10) :
      (v z=0 → v z.reverse=0) ∧ (v z=777000 → v z.reverse=777) ∧
      (v z=858000 → v z.reverse=858) := by
    obtain ⟨z0,z7,z8⟩ := reversed_block_values z hz sz
    dsimp only [v]
    exact ⟨fun h => z0 (by exact_mod_cast h) ▸ (by decide),
      fun h => z7 (by exact_mod_cast h) ▸ (by decide),
      fun h => z8 (by exact_mod_cast h) ▸ (by decide)⟩
  obtain ⟨first,firstRev⟩ := first_blocks s hs small h7 h8 product
  have base : v (x 0)=777000 ∧ v (y 0)=858000 := by
    simp only [v,x,y,Nat.mul_zero,List.drop_zero,first,firstRev]
    decide
  have pow_eq (r : ℕ) : (1000000:ℤ)^r = (10:ℤ)^(6*r) := by rw [pow_mul]; norm_num
  have front (r : ℕ) (hr : r ≤ m) :
      3*(∑ i ∈ range r, v (x i)*(1000000:ℤ)^(r-1-i))*
        (∑ i ∈ range r, v (y i)*(1000000:ℤ)^(r-1-i)) < 2*((1000000:ℤ)^r)^2 := by
    have h := size r hr
    have hrev : 6*r ≤ s.reverse.length := by simpa using h
    dsimp only [v,x,y]
    rw [high_fold s r h,high_fold s.reverse r hrev,pow_eq]
    exact_mod_cast (prefix_constraints s small product r h).1
  have back (r : ℕ) (hr : r ≤ m) :
      (1000000:ℤ)^r ∣ 3*(∑ i ∈ range r, v (x i).reverse*(1000000:ℤ)^i)*
        (∑ i ∈ range r, v (y i).reverse*(1000000:ℤ)^i)+2 := by
    have h := size r hr
    have hrev : 6*r ≤ s.reverse.length := by simpa using h
    simp only [v,x,y,List.reverse_reverse]
    rw [low_fold s r h,low_fold s.reverse r hrev,pow_eq]
    exact_mod_cast (prefix_constraints s small product r h).2
  have rm : R < m := by dsimp [m]; omega
  let B : ℤ := 1000000
  let hf (r : ℕ) (a b : ℕ → ℤ) (k : ℕ) : ℤ :=
    ∑ p ∈ ((range r ×ˢ range r).filter fun p : ℕ×ℕ => p.1+p.2=k), a p.1*b p.2
  let upper (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^(r-1-i)
  let low (r : ℕ) (a : ℕ → ℤ) := ∑ i ∈ range r, a i*B^i

  let flag (z value : ℤ) : ℤ := if z=value then 1 else 0

  have upper_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
      upper r x = c*upper r a := by
    dsimp only [upper]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi),mul_assoc]

  have low_scale (r : ℕ) (x a : ℕ → ℤ) (c : ℤ) (h : ∀ i < r, x i=c*a i) :
      low r x = c*low r a := by
    dsimp only [low]
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [h i (mem_range.mp hi),mul_assoc]

  have upper_next (r : ℕ) (a : ℕ → ℤ) :
      upper (r+1) a=B*upper r a+a r := by
    dsimp only [upper]
    rw [sum_range_succ,mul_sum]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [show r-i=(r-1-i)+1 by omega,pow_succ]
    ring

  have low_next (r : ℕ) (a : ℕ → ℤ) :
      low (r+1) a=low r a+B^r*a r := by simp [low,sum_range_succ,mul_comm]

  have lower_lead (r : ℕ) (a : ℕ → ℤ) (hr : 0 < r) (ha : a 0=1)
      (hn : ∀ i < r,0 ≤ a i) : B^r ≤ B * upper r a := by
    have mem : 0 ∈ range r := mem_range.mpr hr
    have t := single_le_sum (s:=range r) (f:=fun i => a i*B^(r-1-i))
      (fun i hi => mul_nonneg (hn i (mem_range.mp hi)) (by positivity)) mem
    change a 0*B^(r-1-0) ≤ upper r a at t
    simp only [ha,one_mul,Nat.sub_zero] at t
    have e : r=(r-1)+1 := by omega
    calc B^r = B * B^(r-1) := by
           conv_lhs => rw [e,pow_succ]
           rw [mul_comm]
         _ ≤ B * upper r a := mul_le_mul_of_nonneg_left t (by norm_num [B])

  have flag_repr (x rx s t : ℤ) (hs : s≠0) (casesX : x=0 ∨ x=s)
      (zero : x=0 → rx=0) (full : x=s → rx=t) :
      x=s*flag x s ∧ rx=t*flag x s := by
    rcases casesX with h|h
    · have z := zero h
      rw [h,z]
      simp [flag,Ne.symm hs]
    · have z := full h
      rw [h,z]
      simp [flag]

  have pair_repr {x y rx ry : ℤ} (casesX : x=0 ∨ x=777000) (casesY : y=0 ∨ y=858000)
      (xz : x=0 → rx=0) (xf : x=777000 → rx=777)
      (yz : y=0 → ry=0) (yf : y=858000 → ry=858) :
      x=777000*flag x 777000 ∧ y=858000*flag y 858000 ∧
        rx=777*flag x 777000 ∧ ry=858*flag y 858000 := by
    obtain ⟨a,b⟩ := flag_repr x rx 777000 777 (by decide) casesX xz xf
    obtain ⟨c,d⟩ := flag_repr y ry 858000 858 (by decide) casesY yz yf
    exact ⟨a,c,b,d⟩

  have flag_range (x s : ℤ) : flag x s=0 ∨ flag x s=1 := by unfold flag; split <;> simp

  have initial_one (a b : ℕ → ℤ) (ha : a 0=1) (hb : b 0=1) :
      ∀ k < 1, hf 1 a b k=1 := by
    intro k hk
    have : k=0 := by omega
    subst k
    have seteq : ((range 1 ×ˢ range 1).filter (fun p : ℕ×ℕ => p.1+p.2=0)) = {(0,0)} := by decide
    dsimp only [hf]
    rw [seteq,sum_singleton]
    simp [ha,hb]
  let X := fun i => v (x i)
  let Y := fun i => v (y i)
  let RX := fun i => v (x i).reverse
  let RY := fun i => v (y i).reverse
  let a := fun i => flag (X i) 777000
  let b := fun i => flag (Y i) 858000
  have a0 : a 0=1 := by simp [a,flag,X,base.1]
  have b0 : b 0=1 := by simp [b,flag,Y,base.2]
  have posa (i : ℕ) : 0 ≤ a i := by dsimp only [a,flag]; split <;> decide
  have posb (i : ℕ) : 0 ≤ b i := by dsimp only [b,flag]; split <;> decide
  have classifyEntry (i : ℕ) (hi : i < m) (px : X i=0 ∨ X i=777000) (py : Y i=0 ∨ Y i=858000) :
      X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i := by
    obtain ⟨hx,hy⟩ := len i hi
    obtain ⟨ax,ay⟩ := valid i hi
    obtain ⟨x0,x7,_⟩ := rev (x i) hx ax
    obtain ⟨y0,_,y8⟩ := rev (y i) hy ay
    change (X i=0 → RX i=0) at x0
    change (X i=777000 → RX i=777) at x7
    change (Y i=0 → RY i=0) at y0
    change (Y i=858000 → RY i=858) at y8
    exact pair_repr px py x0 x7 y0 y8
  have pat (i : ℕ) (hi : i < R) :
      X i=777000*a i ∧ Y i=858000*b i ∧ RX i=777*a i ∧ RY i=858*b i := by
    apply classifyEntry i (by omega)
    · dsimp only [X,v,x]
      exact_mod_cast (pure i hi).1
    · dsimp only [Y,v,y]
      exact_mod_cast (pure i hi).2
  have step (r : ℕ) (rp : 0 < r) (rr : r ≤ R)
      (ones : ∀ k < r, hf r a b k=1) :
      let H := hf r a b r
      (H=0 ∨ H=1) ∧ (B ∣ 2574*RX r+2331*RY r+2*(1-H)) ∧
      2574*X r+2331*Y r ≤ (if H=0 then 2000000000 else 2000) ∧
      (H+a r+b r=1 → ∀ k<r+1, hf (r+1) a b k=1) := by
    have pattern (i : ℕ) (hi : i < r) := pat i (hi.trans_le rr)
    have ux := upper_scale r X a 777000 (fun i hi => (pattern i hi).1)
    have vy := upper_scale r Y b 858000 (fun i hi => (pattern i hi).2.1)
    have lx := low_scale r RX a 777 (fun i hi => (pattern i hi).2.2.1)
    have ly := low_scale r RY b 858 (fun i hi => (pattern i hi).2.2.2)
    have high := front (r+1) (by omega : r+1 ≤ m)
    change 3*upper (r+1) X*upper (r+1) Y < 2*(B^(r+1))^2 at high
    rw [upper_next,upper_next,ux,vy,pow_succ' B r] at high
    have lowHyp := back (r+1) (by omega : r+1 ≤ m)
    change B^(r+1) ∣ 3*low (r+1) RX*low (r+1) RY+2 at lowHyp
    rw [low_next,low_next,lx,ly] at lowHyp
    have ledA := lower_lead r a rp a0 (fun i _ => posa i)
    have ledB := lower_lead r b rp b0 (fun i _ => posb i)
    have left : 777*B^r ≤ 1000*(777000*upper r a) := by
      norm_num only [B] at ledA ⊢
      linarith only [ledA]
    have right : 858*B^r ≤ 1000*(858000*upper r b) := by
      norm_num only [B] at ledB ⊢
      linarith only [ledB]
    have xpos : 0 ≤ X r := Int.natCast_nonneg _
    have ypos : 0 ≤ Y r := Int.natCast_nonneg _
    exact arithmetic_port r a b (RX r) (RY r) (X r) (Y r)
      (777000*upper r a) (858000*upper r b) rp a0 b0 (fun i _ => posa i) (fun i _ => posb i)
      ones lowHyp rfl rfl xpos ypos left right high
  have inv : ∀ r ≤ R, 0 < r → ∀ k < r, hf r a b k=1 := by
    intro r
    induction r with
    | zero => intro _ h; exact (Nat.lt_irrefl _ h).elim
    | succ r ih =>
      intro h _
      by_cases rz : r=0
      · subst r
        exact initial_one a b a0 b0
      have pr := Nat.pos_of_ne_zero rz
      have rr : r < R := h
      obtain ⟨hc,hm,hu,extend⟩ := step r pr rr.le (ih rr.le pr)
      apply extend
      obtain ⟨hx,hy,rx,ry⟩ := pat r rr
      let H := hf r a b r
      change H + a r + b r = 1
      change H=0 ∨ H=1 at hc
      change (1000000:ℤ) ∣ 2574*RX r+2331*RY r+2*(1-H) at hm
      change 2574*X r+2331*Y r ≤ (if H=0 then 2000000000 else 2000) at hu
      have a01 : a r = 0 ∨ a r = 1 := flag_range (X r) 777000
      have b01 : b r = 0 ∨ b r = 1 := flag_range (Y r) 858000
      split_ifs at hu <;> omega
  have ones := inv R le_rfl rp
  obtain ⟨hc,hm,hu,_⟩ := step R rp le_rfl ones
  let xs := (s.drop (6*R)).take 6
  let ys := (s.reverse.drop (6*R)).take 6
  have sx : ∀ d ∈ xs, d < 10 := fun d h =>
    small d (List.mem_of_mem_drop (List.mem_of_mem_take h))
  have sy : ∀ d ∈ ys, d < 10 := fun d h =>
    small d (List.mem_reverse.mp (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  simp only [RX,RY,v,x,y,List.reverse_reverse] at hm
  obtain ⟨empty,hc3,hc2⟩ := head_bounds xs ys k
    (by simp [xs]; omega) (by simp [ys]; omega) sx sy heads (hf R a b R) hc hm hu
  have frontCeil : 2*(B^(R+1))^2 ≤
      3 * (upper (R+1) X + 1) * (upper (R+1) Y + 1) := by
    have hh := size (R+1) rm
    let P := 10^(s.length-6*(R+1))
    have testX := ends s small (6*(R+1)) hh
    have testY := ends s.reverse (fun d hd => small d (List.mem_reverse.mp hd))
        (6*(R+1)) (by simpa using hh)
    simp only [List.reverse_reverse,List.length_reverse] at testY
    have prod : 3*Nat.ofDigits 10 s.reverse*Nat.ofDigits 10 s+2 =
        2*(10^(6*(R+1))*P)^2 := by
      rw [show 10^(6*(R+1))*P=(10:ℕ)^s.length by
        dsimp [P]; rw [← pow_add,Nat.add_sub_of_le hh]]
      simpa only [← pow_mul, Nat.mul_comm s.length 2] using product
    have lim := (prefix_tests _ P _ _ _ _ _ _ (by positivity) prod
      testX.2.1 testX.2.2 testY.2.1 testY.2.2 testX.1 testY.1).2.1
    dsimp only [upper,B,X,Y,v,x,y]
    rw [high_fold s (R+1) hh,high_fold s.reverse (R+1) (by simpa using hh),pow_eq]
    exact_mod_cast lim
  rw [upper_next,upper_next,pow_succ' B R] at frontCeil
  have fA (i : ℕ) : a i=0 ∨ a i=1 := flag_range (X i) 777000
  have fB (i : ℕ) : b i=0 ∨ b i=1 := flag_range (Y i) 858000
  have limit (e : ℕ)
      (gap : 4000*(2574*(X R+1)+2331*(Y R+1))+3*999999 < 8*(1000000-(e:ℤ))*999999) :
      2^(e+1) ≤ R := by
    by_contra hn
    have cap := coefficient_bound R rp a b fA fB ones empty e (lt_of_not_ge hn)
    obtain ⟨uv,us,vs⟩ := tail_bound R a b (fun i _ => by rcases fA i with h|h <;> omega)
      (fun i _ => by rcases fB i with h|h <;> omega) e ones empty cap
      (upper R X) (upper R Y) (upper_scale R X a 777000 fun i hi => (pat i hi).1)
        (upper_scale R Y b 858000 fun i hi => (pat i hi).2.1)
    have w : 1000000 ≤ B^R := by
      simpa only [pow_one] using (pow_le_pow_right₀ (by decide : 1 ≤ B) rp)
    apply deficit (B^R) (upper R X) (upper R Y) (X R+1) (Y R+1) e w
      (Int.natCast_nonneg _) (by dsimp [X,v]; positivity) (by dsimp [Y,v]; positivity)
      uv us vs gap
    simpa only [B,add_assoc] using frontCeil
  constructor
  · apply limit 922
    dsimp only [X,Y,v,x,y]
    dsimp only [xs,ys] at hc3
    clear * - hc3
    omega
  · intro hk
    have hc2' := hc2 hk
    apply limit 15083
    dsimp only [X,Y,v,x,y]
    dsimp only [xs,ys] at hc2'
    clear * - hc2'
    omega

theorem main : H1 → H2 → OMA.R_oeis_a401895_R1_H3_R3.H1 := by
  intro short long s r k small rp len res h7 h8 pure heads product
  obtain ⟨lim,lim2⟩ := large_gap s r k small rp len h7 h8 pure heads product
  by_cases hk : k ≤ 2
  · apply short s r k small (lim2 hk) len res h7 h8 pure _ product
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at heads ⊢
    rcases heads with h|h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    all_goals have := h.1; omega
  · apply long s r k small lim len res h7 h8 pure _ product
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at heads ⊢
    rcases heads with h|h|h|h
    · have := h.1; omega
    · have := h.1; omega
    · have := h.1; omega
    exact h

end OMA.R_oeis_a401895_R1_H3_R3_H1_R1

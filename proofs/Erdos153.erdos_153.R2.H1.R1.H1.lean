import OMAReductions.R_Erdos153_erdos_153_R2_H1_R1

-- Step Erdos153.erdos_153.R2.H1.R1.H1: hypothesis H1 of reduction Erdos153.erdos_153.R2.H1.R1
-- Credit: @dchaplinsky

namespace Tail231
open Finset
open scoped Pointwise

/-!
Partition the distances z-a into T bins inside [0,B). The increasing
energy is bounded by the Sidon property. We choose a scale so stable
that all short shifts have many pairs on every needed refinement.
The rank band is then chosen to pay for its own loss of density.
All arguments are finite. The upper endpoint of a rank window is open.
-/
def bin (z B T a : ℕ) := T * (z-a) / B

def freq (A : Finset ℕ) (z B T i : ℕ) :=
  (A.filter (fun a => bin z B T a = i)).card

def energy (A : Finset ℕ) (z B T : ℕ) :=
  T * ∑ i ∈ range T, freq A z B T i ^ 2

def lag (A : Finset ℕ) (z B T j : ℕ) :=
  ((A ×ˢ A).filter (fun p => bin z B T p.2 = bin z B T p.1 + j)).card

theorem lag_eq {A : Finset ℕ} {z B T : ℕ} (ht : 0 < T) (j : ℕ)
    (wide : ∀ a ∈ A, z - a < B) :
    lag A z B T j = ∑ i ∈ range T, freq A z B T i * freq A z B T (i+j) := by
  let s := (A ×ˢ A).filter (fun p => bin z B T p.2 = bin z B T p.1 + j)
  have w : Set.MapsTo (fun p : ℕ × ℕ => bin z B T p.1) ↑s ↑(range T) := by
    intro p hp
    have hu := wide _ (mem_product.mp (mem_filter.mp hp).1).1
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr
      (Nat.mul_lt_mul_of_pos_left hu ht))
  change s.card = _
  rw [card_eq_sum_card_fiberwise w]
  refine sum_congr rfl fun i _ => ?_
  unfold freq
  rw [← card_product]
  apply congrArg Finset.card
  ext p
  simp only [s, mem_filter, mem_product]
  grind

theorem en_lower {A : Finset ℕ} {z B T : ℕ} (ht : 0 < T)
    (wide : ∀ a ∈ A, z - a < B) :
    A.card^2 ≤ energy A z B T := by
  have he : A.card = ∑ i ∈ range T, freq A z B T i := by
    apply card_eq_sum_card_fiberwise (f := bin z B T)
    intro a ha
    have hu := wide a ha
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by omega : 0 < B)).mpr
      (Nat.mul_lt_mul_of_pos_left hu ht))
  rw [he]
  simpa only [card_range, Nat.cast_id, energy] using
    (sq_sum_le_card_mul_sum_sq (s := range T) (f := freq A z B T))

/-- Pairs in one cell are diagonal or have distinct nonzero
signed differences of magnitude at most (B-1)/T. -/
theorem en_upper {A : Finset ℕ} {z B T : ℕ} (ht : 0 < T)
    (sid : IsSidon (A : Set ℕ)) (top : ∀ a ∈ A, a ≤ z)
    (wide : ∀ a ∈ A, z - a < B) :
    energy A z B T ≤ T * A.card + 2 * B := by
  let s := (A ×ˢ A).filter (fun p => bin z B T p.2 = bin z B T p.1 + 0)
  have he : energy A z B T = T * s.card := by
    have hh : s.card = lag A z B T 0 := rfl
    simp only [hh, lag_eq ht 0 wide, energy, Nat.add_zero, sq]
  let P := fun p : ℕ × ℕ => p.1 = p.2
  have hdiag : (s.filter P).card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp q hq h
      have hp' : p.1 = p.2 := (mem_filter.mp hp).2
      have hq' : q.1 = q.2 := (mem_filter.mp hq).2
      exact Prod.ext h (hp'.symm.trans (h.trans hq'))
  let t := s.filter (fun p => ¬ P p)
  let c := (B-1)/T
  have parts : ∀ p ∈ t, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≠ p.2 ∧
      p.1 ≤ c + p.2 ∧ p.2 ≤ c + p.1 := by
    rintro ⟨a,b⟩ hp
    obtain ⟨hp, hn⟩ := mem_filter.mp hp
    obtain ⟨hp, heq⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    refine ⟨ha,hb,hn,?_⟩
    have za := top a ha
    have zb := top b hb
    have ba := wide a ha
    have hB : 0 < B := by omega
    change T * (z-b) / B = T * (z-a) / B + 0 at heq
    have h1 := Nat.div_mul_le_self (T*(z-a)) B
    have h2 := Nat.div_mul_le_self (T*(z-b)) B
    have h3 := Nat.lt_div_mul_add (a := T*(z-a)) hB
    have h4 := Nat.lt_div_mul_add (a := T*(z-b)) hB
    rw [heq, Nat.add_zero] at h2 h4
    have ez := Nat.mul_le_mul_left T za
    have ez' := Nat.mul_le_mul_left T zb
    simp only [Nat.mul_sub] at h1 h2 h3 h4
    have hab : a-b ≤ c := by
      apply (Nat.le_div_iff_mul_le ht).2
      rw [mul_comm, Nat.mul_sub]
      omega
    have hba : b-a ≤ c := by
      apply (Nat.le_div_iff_mul_le ht).2
      rw [mul_comm, Nat.mul_sub]
      omega
    dsimp
    omega
  have hcard : t.card ≤ 2*c := by
    have ht' : t.card ≤ (Icc 0 (2*c) \ {c}).card := by
      apply card_le_card_of_injOn (fun p => c+p.1-p.2)
      · intro p hp
        obtain ⟨_,_,hne,h1,h2⟩ := parts _ hp
        simp only [Finset.mem_coe, mem_sdiff, mem_Icc, mem_singleton]
        omega
      · intro p hp q hq hh
        obtain ⟨ha,hb,hn,_,h2⟩ := parts _ hp
        obtain ⟨hu,hv,_,_,h3⟩ := parts _ hq
        change c+p.1-p.2 = c+q.1-q.2 at hh
        rcases sid p.1 ha q.1 hu q.2 hv p.2 hb (by omega) with h | h
        · exact Prod.ext h.1 h.2.symm
        · exact (hn h.1).elim
    rw [card_sdiff_of_subset (show ({c} : Finset ℕ) ⊆ Icc 0 (2*c) from singleton_subset_iff.mpr (mem_Icc.mpr ⟨Nat.zero_le _, by rw [two_mul]; exact Nat.le_add_right _ _⟩)),
        Nat.card_Icc, card_singleton] at ht'
    omega
  rw [he, ← card_filter_add_card_filter_not (s := s) P, mul_add]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ hdiag) ((Nat.mul_le_mul_left T hcard).trans ?_)
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left 2 (by rw [mul_comm];exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _))

def errorSq (m c x : ℕ) := (m*x)^2 + c^2 - 2*(m*x)*c

theorem error_id (m c x : ℕ) :
    errorSq m c x + 2*(m*x)*c = (m*x)^2 + c^2 :=
  Nat.sub_add_cancel (two_mul_le_add_sq _ _)

theorem cross (m c x y : ℕ) :
    c^2 ≤ 2*m^2*(x*y) + errorSq m c x + errorSq m c y := by
  nlinarith only [error_id m c x, error_id m c y, two_mul_le_add_sq (m*x+m*y) c]

/-- In a coarse cell of mass c, compare its fine counts with c/m.
Each squared deviation is charged at most twice. -/
theorem block (f : ℕ → ℕ) {m j c : ℕ} (hm : 0 < m) (hj : 2*j ≤ m)
    (hc : ∑ i ∈ range m, f i = c) :
    5*c^2 ≤ 4*m*(∑ i ∈ range m, f i*f (i+j)) + 4*m*(∑ i ∈ range m, f i^2) := by
  let e := fun i => errorSq m c (f i)
  have he : (∑ i ∈ range m, e i) + m*c^2 = m^2 * ∑ i ∈ range m, f i^2 := by
    have hh := sum_congr (s₁ := range m) rfl (fun i _ => error_id m c (f i))
    simp only [sum_add_distrib, mul_pow, ← sum_mul, ← mul_sum, hc, sum_const,
      card_range, smul_eq_mul] at hh
    unfold e
    nlinarith only [hh]
  have h := sum_le_sum (s := range (m-j)) (fun i _ => cross m c (f i) (f (i+j)))
  simp only [sum_const, card_range, smul_eq_mul, sum_add_distrib, ← mul_sum] at h
  have sub (g : ℕ → ℕ) : ∑ i ∈ range (m-j), g i ≤ ∑ i ∈ range m, g i :=
    sum_le_sum_of_subset (range_mono (Nat.sub_le m j))
  have hs : ∑ i ∈ range (m-j), e (i+j) ≤ ∑ i ∈ range m, e i := by
    have h' := sum_range_add e j (m-j)
    rw [Nat.add_sub_of_le (by omega : j ≤ m)] at h'
    simp_rw [Nat.add_comm _ j]
    exact (Nat.le_add_left _ _).trans_eq h'.symm
  have hx := Nat.mul_le_mul_left (2*m^2) (sub (fun i => f i * f (i+j)))
  have ht := Nat.mul_le_mul_right (c^2) (show m ≤ 2*(m-j) by omega)
  apply Nat.le_of_mul_le_mul_left _ hm
  dsimp only [e] at he hs
  have he' := sub e
  dsimp only [e] at he'
  nlinarith only [h, hs, he', he, ht, hx]

theorem partition (f : ℕ → ℕ) (T m : ℕ) :
    ∑ i ∈ range (T*m), f i = ∑ t ∈ range T, ∑ i ∈ range m, f (t*m+i) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Nat.succ_mul, sum_range_add f, ih, sum_range_succ]

theorem refine_freq (A : Finset ℕ) (z B T t : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ range m, freq A z B (T*m) (t*m+i) = freq A z B T t := by
  have he : ∀ a, bin z B (T*m) a / m = bin z B T a := by
    intro a
    unfold bin
    rw [Nat.div_div_eq_div_mul, mul_comm B m, mul_comm T m, mul_assoc,
        Nat.mul_div_mul_left _ _ hm]
  let g := fun a => bin z B (T*m) a
  have eq : ∑ i ∈ Ico (t*m) (t*m+m), freq A z B (T*m) i =
      (A.filter (fun a => g a ∈ Ico (t*m) (t*m+m))).card :=
    sum_card_fiberwise_eq_card_filter _ _ g
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at eq
  rw [eq]
  unfold freq
  apply congrArg Finset.card
  ext a
  simp only [mem_filter, mem_Ico, ← he a, g]
  constructor
  · rintro ⟨ha,h1,h2⟩
    refine ⟨ha,le_antisymm ?_ ((Nat.le_div_iff_mul_le hm).2 h1)⟩
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).2 (by rw [Nat.succ_mul]; exact h2))
  · rintro ⟨ha,heq⟩
    rw [← heq]
    exact ⟨ha, Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hm⟩

/-- Small energy gain forces many pairs in every short prescribed shift. -/
theorem correlate {A : Finset ℕ} {z B T m j : ℕ} (ht : 0 < T)
    (wide : ∀ a ∈ A, z - a < B) (hm : 0 < m) (hj : 2*j ≤ m)
    (stable : 8 * energy A z B (T*m) ≤ 8 * energy A z B T + A.card^2) :
    A.card^2 ≤ 8*(T*m)*lag A z B (T*m) j := by
  have hc := sum_le_sum (s := range T) (fun t _ =>
    block (fun i => freq A z B (T*m) (t*m+i)) hm hj (refine_freq A z B T t hm))
  simp only [sum_add_distrib, ← mul_sum, ← add_assoc] at hc
  have h1 := en_lower ht wide
  rw [lag_eq (by positivity) j wide, partition _ T m]
  unfold energy at stable h1
  rw [partition _ T m] at stable
  nlinarith only [stable, h1, Nat.mul_le_mul_left T hc]

def Stable (A : Finset ℕ) (z B T P : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ P → 8 * energy A z B (T*m) ≤ 8 * energy A z B T + A.card^2

/-- After j unsuccessful refinements some bounded scale has
energy at least j times the square of the size divided by eight. -/
theorem scales (P Q : ℕ → ℕ) (j : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset ℕ) (z B : ℕ),
      (∃ T, 0 < T ∧ Q T ≤ N ∧ Stable A z B T (P T)) ∨
      ∃ T, 0 < T ∧ T ≤ N ∧ j*A.card^2 ≤ 8*energy A z B T := by
  induction j with
  | zero =>
    exact ⟨1, fun _ _ _ => Or.inr ⟨1, Nat.one_pos, le_rfl, by simp⟩⟩
  | succ j ih =>
    obtain ⟨N,hN⟩ := ih
    let f := fun t => Q t + t*P t
    let W := (range (N+1)).sup f
    refine ⟨N + W, fun A z B => ?_⟩
    rcases hN A z B with ⟨T,ht,hq,hs⟩ | ⟨T,ht,hb,he⟩
    · exact Or.inl ⟨T,ht,hq.trans (Nat.le_add_right _ _),hs⟩
    have hu : Q T + T*P T ≤ W := le_sup (f := f) (mem_range.mpr (by omega : T < N+1))
    by_cases ok : Stable A z B T (P T)
    · exact Or.inl ⟨T,ht,by omega,ok⟩
    unfold Stable at ok
    push Not at ok
    obtain ⟨m,hm,hp,hj⟩ := ok
    refine Or.inr ⟨T*m, by positivity, (Nat.mul_le_mul_left T hp).trans (by omega), ?_⟩
    rw [Nat.succ_mul]
    omega

theorem choose_scale (P Q : ℕ → ℕ) (D : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset ℕ) (z : ℕ), 0 < A.card → N ≤ A.card →
      IsSidon (A : Set ℕ) → (∀ a ∈ A, a ≤ z) → (∀ a ∈ A, z-a < D*A.card^2) →
      ∃ T, 0 < T ∧ Q T ≤ N ∧ Stable A z (D*A.card^2) T (P T) := by
  obtain ⟨N,hN⟩ := scales P Q (8*(1+2*D)+1)
  refine ⟨N, fun A z ha hn sid top wide => ?_⟩
  rcases hN A z (D*A.card^2) with h | ⟨T,ht,hb,he⟩
  · exact h
  have up := en_upper ht sid top wide
  have hh := Nat.mul_le_mul_right A.card (hb.trans hn)
  have hp : 0 < A.card^2 := by positivity
  exfalso
  nlinarith only [up,he,hh,hp]

theorem location {v d z b u B F : ℕ} (hB : 0 < B) (hf : 0 < F)
    (hv : v ≤ z) (hd : d ≤ z) (hb : b ≤ z) (hu : u ≤ b)
    (large : 3*B ≤ F*(z-b))
    (crossed : bin z B F d = bin z B F v + (F*(b-u)/B + 2)) :
    d+b ≤ v+u ∧ v+u < d+z := by
  have div_bounds (a : ℕ) : F*a/B*B ≤ F*a ∧ F*a < F*a/B*B+B :=
    ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add hB⟩
  have h1 := div_bounds (z-d)
  have h2 := div_bounds (z-v)
  have h3 := div_bounds (b-u)
  unfold bin at crossed
  rw [crossed, add_mul, add_mul] at h1
  have h4 := Nat.mul_le_mul_left F hd
  have h5 := Nat.mul_le_mul_left F hv
  have h6 := Nat.mul_le_mul_left F hb
  have h7 := Nat.mul_le_mul_left F hu
  simp only [Nat.mul_sub] at h1 h2 h3 large
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hf
    rw [mul_add,mul_add]
    omega
  · by_contra! he
    have hh := Nat.mul_le_mul_left F he
    rw [mul_add,mul_add] at hh
    omega

theorem shift_bound {B T m a : ℕ} (hb : 0 < B) (hm : 8 ≤ m)
    (ha : 4*T*a ≤ B) :
    2*((T*m)*a/B + 2) ≤ m := by
  have x := Nat.div_mul_le_self ((T*m)*a) B
  have w : 4*((T*m)*a/B)*B ≤ m*B := by
    nlinarith only [x, Nat.mul_le_mul_left m ha]
  have := Nat.le_of_mul_le_mul_right w hb
  omega

/-- Refine by eight times the integer part of B/(z-b).
A shift two cells beyond the rounded offset b-u keeps the
whole pair of cells inside the prescribed window. -/
theorem near {A : Finset ℕ} {D T L M z b u : ℕ} (hn : 0 < A.card)
    (ht : 0 < T) (top : ∀ a ∈ A, a ≤ z)
    (wide : ∀ a ∈ A, z-a < D*A.card^2)
    (stable : Stable A z (D*A.card^2) T (8*(D*(L*M))))
    (hb : b ∈ A) (hz : b < z) (hu : u ≤ b)
    (small : 4*T*(b-u) ≤ D*A.card^2)
    (hgap : A.card^2 ≤ L*M*(z-b)) :
    z-b ≤ 64*T*D * ((A ×ˢ A).filter
      (fun p => p.2+b ≤ p.1+u ∧ p.1+u < p.2+z)).card := by
  let B := D*A.card^2
  let g := z-b
  let m := 8*(B/g)
  let j := (T*m)*(b-u)/B+2
  have hg : 0 < g := Nat.sub_pos_of_lt hz
  have hgB : g < B := wide b hb
  have hB := hg.trans hgB
  have hm : 8 ≤ m := Nat.le_mul_of_pos_right _ (Nat.div_pos hgB.le hg)
  have hm' : 0 < m := by omega
  have hlim : B/g ≤ D*(L*M) := by
    apply Nat.le_of_mul_le_mul_right _ hg
    refine (Nat.div_mul_le_self _ _).trans ?_
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ hgap
  have hmax : m*g ≤ 8*B := by
    unfold m
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hmin : 3*B ≤ (T*m)*g := by
    rw [mul_assoc]
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ ht)
    have hl := Nat.lt_div_mul_add (a := B) hg
    have hu' := Nat.le_mul_of_pos_left g (Nat.div_pos hgB.le hg)
    unfold m
    rw [mul_assoc]
    omega
  have h2 : 2*j ≤ m := shift_bound hB hm small
  have hco := correlate ht wide hm' h2 (stable _ hm' (Nat.mul_le_mul_left 8 hlim))
  let Z := ((A ×ˢ A).filter (fun p => p.2+b ≤ p.1+u ∧ p.1+u < p.2+z)).card
  have hsub : lag A z B (T*m) j ≤ Z := by
    apply card_le_card
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    obtain ⟨hv,hd⟩ := mem_product.mp h
    exact mem_filter.mpr ⟨h,location hB (by positivity) (top _ hv) (top _ hd) hz.le hu hmin hh⟩
  have hx : A.card^2 ≤ 8*(T*m)*Z := hco.trans (Nat.mul_le_mul_left _ hsub)
  change g ≤ 64*T*D*Z
  apply Nat.le_of_mul_le_mul_left _ (show 0 < A.card^2 by positivity)
  calc
    _ ≤ 8*(T*m)*Z*g := Nat.mul_le_mul_right _ hx
    _ = 8*T*Z*(m*g) := by ring
    _ ≤ 8*T*Z*(8*B) := Nat.mul_le_mul_left _ hmax
    _ = _ := by unfold B; ring

/-- For a fixed anchor d, tag a sum by the order of its summands.
The tag and the sum determine the ordered pair. -/
theorem double231 {A U : Finset ℕ} (sid : IsSidon (A : Set ℕ)) (sub : U ⊆ A)
    (b z : ℕ) :
    let R := fun x => ((A+A).filter (fun y => y < x)).card
    (∑ u ∈ U, ((A ×ˢ A).filter (fun p =>
      p.2+b ≤ p.1+u ∧ p.1+u < p.2+z)).card) ≤
      2 * ∑ d ∈ A, (R (d+z) - R (d+b)) := by
  intro R
  let F := fun d : ℕ => (A ×ˢ U).filter (fun p =>
    d+b ≤ p.1+p.2 ∧ p.1+p.2 < d+z)
  calc
    _ = ∑ d ∈ A, (F d).card := by
      simp only [F, Finset.card_filter, Finset.sum_product_right]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro d _
      by_cases bz : b ≤ z
      · let T := fun h : ℕ => (A+A).filter (fun y => y < d+h)
        have inc : T b ⊆ T z := by
          intro y hy
          obtain ⟨hy, hlt⟩ := mem_filter.mp hy
          exact mem_filter.mpr ⟨hy, by omega⟩
        let code := fun p : ℕ × ℕ =>
          (if p.1 ≤ p.2 then (0 : ℕ) else 1, p.1+p.2)
        calc
          (F d).card ≤ (range 2 ×ˢ (T z \ T b)).card := by
            apply Finset.card_le_card_of_injOn code
            · intro p hp
              obtain ⟨hpair, hlo, hhi⟩ := mem_filter.mp hp
              obtain ⟨ha, hu⟩ := mem_product.mp hpair
              apply mem_product.mpr
              constructor
              · change (if p.1 ≤ p.2 then (0 : ℕ) else 1) ∈ range 2
                rw [mem_range]
                split <;> omega
              · change p.1 + p.2 ∈ T z \ T b
                refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨?_, hhi⟩, ?_⟩
                · exact mem_add.mpr ⟨p.1, ha, p.2, sub hu, rfl⟩
                · exact fun h => (not_lt_of_ge hlo) (mem_filter.mp h).2
            · intro p hp q hq he
              obtain ⟨ha, hu⟩ := mem_product.mp (mem_filter.mp hp).1
              obtain ⟨hc, hv⟩ := mem_product.mp (mem_filter.mp hq).1
              have hs : p.1 + p.2 = q.1 + q.2 := congrArg Prod.snd he
              have ht : (if p.1 ≤ p.2 then (0 : ℕ) else 1) =
                  (if q.1 ≤ q.2 then (0 : ℕ) else 1) := congrArg Prod.fst he
              rcases sid p.1 ha q.1 hc p.2 (sub hu) q.2 (sub hv) hs with h | h
              · exact Prod.ext h.1 h.2
              · obtain ⟨h₁, h₂⟩ := h
                split_ifs at ht <;> apply Prod.ext <;> omega
          _ = 2 * (R (d+z) - R (d+b)) := by
            change _ = 2 * ((T z).card - (T b).card)
            rw [card_product, card_range, card_sdiff_of_subset inc]
      · have empty : F d = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro p hp
          obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hp
          omega
        rw [empty, card_empty]
        exact Nat.zero_le _

theorem dyadic231 (h k : ℕ) (hk : 0 < k) :
    (h : ℝ) ≤ 2 * ∑ i ∈ Ico k (2^h*k), 1 / (i : ℝ) := by
  induction h with
  | zero => simp
  | succ h ih =>
    let t := 2^h*k
    have kt : k ≤ t := Nat.le_mul_of_pos_left _ (by positivity)
    have ht : 0 < t := hk.trans_le kt
    have block : (1 : ℝ) ≤ 2 * ∑ i ∈ Ico t (2*t), 1 / (i : ℝ) := by
      calc
        (1 : ℝ) = 2 * ∑ _i ∈ Ico t (2*t), 1 / (2 * (t : ℝ)) := by
          rw [sum_const, Nat.card_Ico, show 2*t-t = t by omega, nsmul_eq_mul]
          have hp : (0 : ℝ) < t := Nat.cast_pos.mpr ht
          field_simp
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
          obtain ⟨lo, hi'⟩ := mem_Ico.mp hi
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (ht.trans_le lo))
            (by exact_mod_cast hi'.le)
    have top : 2^(h+1)*k = 2*t := by rw [pow_succ', mul_assoc]
    rw [Nat.cast_succ, top, ← sum_Ico_consecutive _ kt (show t ≤ 2*t by omega), mul_add]
    exact add_le_add ih block

theorem ranks231 (A : Finset ℕ) :
    let q := fun b => (A.filter (b ≤ ·)).card
    Set.InjOn q (A : Set ℕ) ∧ A.image q = Icc 1 A.card := by
  intro q
  have dec : StrictAntiOn q (A : Set ℕ) := by
    intro b hb c _ hbc
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain ⟨hiA, hci⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hiA, hbc.le.trans hci⟩
    · intro sub
      have hb' : b ∈ A.filter (b ≤ ·) := mem_filter.mpr ⟨hb, le_rfl⟩
      exact hbc.not_ge (mem_filter.mp (sub hb')).2
  refine ⟨dec.injOn, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, le_rfl⟩⟩,
      card_filter_le _ _⟩
  · rw [card_image_of_injOn dec.injOn, Nat.card_Icc]
    omega

def rank (A : Finset ℕ) (b : ℕ) := (A.filter (b ≤ ·)).card

/-- The selected ranks fill H C dyadic blocks. Their points lie
above every member of U, but within a quarter of one coarse cell.
The size of U is at least the size of A divided by C. -/
def Band (A : Finset ℕ) (T B L : ℕ) (H : ℕ → ℕ) : Prop :=
  ∃ (C k : ℕ) (U : Finset ℕ), 0 < C ∧ 0 < k ∧ A.card ≤ L*k ∧
    2^(H C)*k ≤ A.card ∧ U ⊆ A ∧ A.card ≤ C*U.card ∧
    ∀ b ∈ A, rank A b ∈ Ico k (2^(H C)*k) →
      ∀ u ∈ U, u ≤ b ∧ 4*T*(b-u) ≤ B

def cutoff (H : ℕ → ℕ) (C : ℕ) := 4*C*2^(H (2*C))

theorem cutoff_pos (H : ℕ → ℕ) {C : ℕ} (hc : 0 < C) : 0 < cutoff H C := by
  unfold cutoff
  positivity

theorem band_now (A : Finset ℕ) (z T B i : ℕ) (H : ℕ → ℕ) {C L : ℕ}
    (hc : 0 < C) (hl : cutoff H C ≤ L) (hn : L ≤ A.card)
    (top : ∀ a ∈ A, a ≤ z)
    (hu : A.card ≤ C * (A.filter (fun u => 4*T*(z-u) ≤ (i+1)*B)).card)
    (lo : ∀ b ∈ A, A.card ≤ cutoff H C * rank A b → i*B ≤ 4*T*(z-b)) :
    Band A T B L H := by
  let c := cutoff H C
  have hp : 0 < c := cutoff_pos H hc
  let k := A.card/c + 1
  let t := 2^(H (2*C))*k
  have hk : 0 < k := Nat.succ_pos _
  have lt : A.card ≤ c*k := (Nat.lt_mul_div_succ _ hp).le
  have ht : 2*C*t ≤ A.card := by
    have h1 := Nat.div_mul_le_self A.card c
    have h2 : c ≤ A.card := hl.trans hn
    have h3 : 2*(2*C*t) = A.card/c*c+c := by
      unfold t k
      rw [show A.card/c*c+c = (A.card/c+1)*c by ring]
      conv => rhs; rhs; unfold c cutoff
      ring
    omega
  have ht' : t ≤ A.card := (Nat.le_mul_of_pos_left t (by positivity : 0 < 2*C)).trans ht
  let S := A.filter (fun u => 4*T*(z-u) ≤ (i+1)*B)
  let U := S.filter (fun u => t ≤ rank A u)
  have size : (S.filter (fun u => ¬ t ≤ rank A u)).card ≤ t := by
    conv => rhs; rw [← card_range t]
    apply card_le_card_of_injOn (rank A)
    · intro u hm
      exact mem_range.mpr (lt_of_not_ge (mem_filter.mp hm).2)
    · exact (ranks231 A).1.mono fun u hm => (mem_filter.mp (mem_filter.mp hm).1).1
  have bound : A.card ≤ 2*C*U.card := by
    have h4 : S.card ≤ U.card + t := by
      have hh := card_filter_add_card_filter_not (s := S) (fun u => t ≤ rank A u)
      exact hh.symm.le.trans (Nat.add_le_add_left size _)
    change A.card ≤ C * S.card at hu
    have h5 := hu.trans (Nat.mul_le_mul_left C h4)
    nlinarith only [h5,ht]
  refine ⟨2*C,k,U,by positivity,hk,lt.trans (Nat.mul_le_mul_right k hl),ht',
    fun u hm => (mem_filter.mp (mem_filter.mp hm).1).1,bound,?_⟩
  intro b hb hq u hm
  obtain ⟨h1,h2⟩ := mem_Ico.mp hq
  obtain ⟨huS,htu⟩ := mem_filter.mp hm
  obtain ⟨hua,hu'⟩ := mem_filter.mp huS
  have hu_le : u ≤ b := by
    by_contra! h
    have hr : rank A u ≤ rank A b := by
      apply card_le_card
      exact fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, h.le.trans (mem_filter.mp ha).2⟩
    exact h2.not_ge (htu.trans hr)
  have hb' := lo b hb (lt.trans (Nat.mul_le_mul_left _ h1))
  have hz := top b hb
  have hu'' : 4*T*(z-u) = 4*T*(z-b) + 4*T*(b-u) := by
    rw [← mul_add, show z-b+(b-u) = z-u by omega]
  rw [Nat.succ_mul i B, hu''] at hu'
  exact ⟨hu_le,by omega⟩

/-- Move the cutoff towards the endpoint while there are still enough points. -/
theorem band_exists (H : ℕ → ℕ) (i : ℕ) :
    ∀ C : ℕ, 0 < C → ∃ W : ℕ, ∀ L : ℕ, W ≤ L →
      ∀ (A : Finset ℕ) (z T B : ℕ), L ≤ A.card → (∀ a ∈ A, a ≤ z) →
        A.card ≤ C*(A.filter (fun u => 4*T*(z-u) ≤ (i+1)*B)).card →
        Band A T B L H := by
  induction i with
  | zero =>
    intro C hc
    exact ⟨cutoff H C, fun L hl A z T B hn top hu =>
      band_now A z T B 0 H hc hl hn top hu (fun _ _ _ => by simp)⟩
  | succ i ih =>
    intro C hc
    obtain ⟨W,hw⟩ := ih (cutoff H C) (cutoff_pos _ hc)
    refine ⟨W + cutoff H C, fun L hl A z T B hn top hu => ?_⟩
    by_cases h : A.card ≤ cutoff H C * (A.filter (fun u => 4*T*(z-u) ≤ (i+1)*B)).card
    · exact hw _ (by omega) A z T B hn top h
    apply band_now A z T B (i+1) H hc (by omega) hn top hu
    intro b hb he
    by_contra! hlt
    apply h
    refine he.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro a ha
    obtain ⟨ha,hba⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ha, (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hba z)).trans hlt.le⟩

theorem band_top (H : ℕ → ℕ) (T : ℕ) :
    ∃ L : ℕ, ∀ (A : Finset ℕ) (z B : ℕ), L ≤ A.card → (∀ a ∈ A, a ≤ z) →
       (∀ a ∈ A, z-a < B) → Band A T B L H := by
  obtain ⟨W,hw⟩ := band_exists H (4*T) 1 Nat.one_pos
  refine ⟨W, fun A z B hn top wide => hw _ le_rfl _ _ _ _ hn top ?_⟩
  rw [one_mul]
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨ha, Nat.mul_le_mul (Nat.le_succ _) (wide _ ha).le⟩

def twice (A : Finset ℕ) (z b : ℕ) :=
  (A.filter (fun t => 2*b ≤ z+t)).card

def jump (A : Finset ℕ) (z d b : ℕ) :=
  ((A+A).filter (fun y => y < d+z)).card - ((A+A).filter (fun y => y < d+b)).card

def Density (A : Finset ℕ) (z L M : ℕ) : Prop :=
  ∀ b ∈ A, A.card ≤ L*rank A b → A.card*rank A b ≤ M*(z-b)

/-- Apply the hypothesis at the least point of the doubled tail. -/
theorem twice_bound {A : Finset ℕ} {z L M b : ℕ}
    (hd : Density A z L M) (hb : b ∈ A) (hz : b ≤ z)
    (hcut : A.card ≤ L*rank A b) :
    0 < rank A b ∧ rank A b ≤ twice A z b ∧ A.card * twice A z b ≤ 2*M*(z-b) := by
  let S := A.filter (fun t => 2*b ≤ z+t)
  have he : b ∈ S := mem_filter.mpr ⟨hb,by omega⟩
  have hr : rank A b ≤ S.card := by
    apply card_le_card
    intro t ht
    obtain ⟨ht,hbt⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht,by omega⟩
  refine ⟨card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,le_rfl⟩⟩,hr,?_⟩
  let hS : S.Nonempty := ⟨b,he⟩
  let a := S.min' hS
  have ha : a ∈ S := min'_mem S hS
  obtain ⟨ha',hba⟩ := mem_filter.mp ha
  have hs : S.card ≤ rank A a := by
    apply card_le_card
    exact fun t ht => mem_filter.mpr ⟨(mem_filter.mp ht).1, min'_le S t ht⟩
  have hx := hd a ha' (hcut.trans (Nat.mul_le_mul_left _ (hr.trans hs)))
  have hy : z-a ≤ 2*(z-b) := by omega
  refine (Nat.mul_le_mul_left _ hs).trans (hx.trans ?_)
  rw [mul_comm 2 M, mul_assoc]
  exact Nat.mul_le_mul_left _ hy

def factor (T D M C : ℕ) := 256*T*D*M*C

theorem gain {A U : Finset ℕ} {z T D L M b C : ℕ}
    (hn : 0 < A.card) (ht : 0 < T)
    (sid : IsSidon (A : Set ℕ)) (top : ∀ a ∈ A, a ≤ z)
    (wide : ∀ a ∈ A, z-a < D*A.card^2)
    (stable : Stable A z (D*A.card^2) T (8*(D*(L*M))))
    (hd : Density A z L M) (hb : b ∈ A) (hcut : A.card ≤ L*rank A b)
    (sub : U ⊆ A) (size : A.card ≤ C*U.card)
    (band : ∀ u ∈ U, u ≤ b ∧ 4*T*(b-u) ≤ D*A.card^2) :
    A.card^2 * twice A z b ≤ factor T D M C * ∑ d ∈ A, jump A z d b := by
  have gap : A.card^2 ≤ L*M*(z-b) := by
    calc
      _ = A.card*A.card := sq _
      _ ≤ A.card*(L*rank A b) := Nat.mul_le_mul_left _ hcut
      _ = L*(A.card*rank A b) := by ring
      _ ≤ L*(M*(z-b)) := Nat.mul_le_mul_left _ (hd b hb hcut)
      _ = _ := by ring
  have hz : b < z := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h,mul_zero] at gap
    exact (by positivity : 0 < A.card^2).not_ge gap
  have tot := sum_le_sum (s := U) (fun u hu => near hn ht top wide stable hb hz
    (band u hu).1 (band u hu).2 gap)
  rw [sum_const, smul_eq_mul, ← mul_sum] at tot
  have hc : U.card*(z-b) ≤ 64*T*D * (2 * ∑ d ∈ A, jump A z d b) :=
    tot.trans (Nat.mul_le_mul_left _ (double231 sid sub b z))
  have hr := (twice_bound hd hb hz.le hcut).2.2
  calc
    _ = A.card*(A.card * twice A z b) := by ring
    _ ≤ (C*U.card)*(2*M*(z-b)) := Nat.mul_le_mul size hr
    _ = (2*M*C)*(U.card*(z-b)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (2*M*C) hc).trans (by unfold factor; exact le_of_eq (by ring))

/-- Cauchy over anchors. One power of the rank remains downstairs. -/
theorem weighted (A : Finset ℕ) {q r F : ℕ} (f : ℕ → ℕ)
    (hn : 0 < A.card) (hq : 0 < q) (hr : q ≤ r)
    (hg : A.card^2*r ≤ F*∑ d ∈ A, f d) :
    (A.card : ℝ)^3 * (1/(q : ℝ)) ≤
      (F : ℝ)^2 * ∑ d ∈ A, (f d : ℝ)^2 / ((q : ℝ)^2*r) := by
  have hc : (∑ d ∈ A, f d)^2 ≤ A.card * ∑ d ∈ A, f d^2 :=
    sq_sum_le_card_mul_sum_sq
  have hu : A.card^3 * q * r ≤ F^2 * ∑ d ∈ A, f d^2 := by
    apply Nat.le_of_mul_le_mul_left _ hn
    calc
      _ ≤ A.card*(A.card^3*r*r) := by gcongr
      _ = (A.card^2*r)^2 := by ring
      _ ≤ (F*∑ d ∈ A, f d)^2 := by gcongr
      _ = F^2*(∑ d ∈ A, f d)^2 := mul_pow _ _ _
      _ ≤ F^2*(A.card*∑ d ∈ A, f d^2) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  have hp : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : (0 : ℝ) < r := by exact_mod_cast (hq.trans_le hr)
  rw [← sum_div, ← mul_div_assoc, ← mul_div_assoc, mul_one]
  rw [div_le_div_iff₀ hp (by positivity)]
  have he : (A.card : ℝ)^3 * q * r ≤ (F : ℝ)^2 * ∑ d ∈ A, (f d : ℝ)^2 := by
    exact_mod_cast hu
  nlinarith only [mul_le_mul_of_nonneg_right he hp.le]

def height (K T D M C : ℕ) := 8*K*factor T D M C ^ 2

noncomputable def score (A : Finset ℕ) (z d b : ℕ) : ℝ :=
  (jump A z d b : ℝ)^2 / ((rank A b : ℝ)^2 * (twice A z b : ℝ))

theorem accumulate {A : Finset ℕ} {z K F k : ℕ} (hz : z ∈ A)
    (hk : 0 < k) (hf : 0 < F)
    (hmax : 2^(8*K*F^2)*k ≤ A.card)
    (all : ∀ b ∈ A, rank A b ∈ Ico k (2^(8*K*F^2)*k) →
      b ≠ z ∧ (A.card : ℝ)^3 * (1/(rank A b : ℝ)) ≤
          (F : ℝ)^2 * ∑ d ∈ A, score A z d b) :
    ∃ d ∈ A, 4*((K : ℝ)*(A+A).card) ≤ ∑ b ∈ A.erase z, score A z d b := by
  let h := 8*K*F^2
  let I := Ico k (2^h*k)
  let S := A.filter (fun b => rank A b ∈ I)
  have ex : S.image (rank A) = I := by
    ext x
    constructor
    · rintro hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hb).2
    · intro hx
      obtain ⟨hl,hu⟩ := mem_Ico.mp hx
      have hh : x ∈ A.image (rank A) := by
        rw [show A.image (rank A) = Icc 1 A.card from (ranks231 A).2]
        exact mem_Icc.mpr ⟨hk.trans_le hl,hu.le.trans hmax⟩
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hh
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hx⟩,rfl⟩
  have hs : S ⊆ A.erase z := by
    intro b hb
    obtain ⟨hb,hr⟩ := mem_filter.mp hb
    exact mem_erase.mpr ⟨(all b hb hr).1,hb⟩
  have hh : (h : ℝ) ≤ 2 * ∑ b ∈ S, 1/(rank A b : ℝ) := by
    have hu : (h : ℝ) ≤ 2 * ∑ i ∈ I, 1/(i : ℝ) := dyadic231 h k hk
    have hi : Set.InjOn (rank A) (S : Set ℕ) :=
      (ranks231 A).1.mono (fun _ hm => (mem_filter.mp hm).1)
    rw [← ex, sum_image hi] at hu
    exact hu
  have mid := sum_le_sum (s := S) (fun b hb =>
    (all b (mem_filter.mp hb).1 (mem_filter.mp hb).2).2)
  rw [← mul_sum, ← mul_sum, sum_comm] at mid
  have hx : ∑ d ∈ A, ∑ b ∈ S, score A z d b ≤
      ∑ d ∈ A, ∑ b ∈ A.erase z, score A z d b := by
    apply sum_le_sum
    intro d _
    apply sum_le_sum_of_subset_of_nonneg hs
    intro b _ _
    unfold score
    positivity
  have hF : (0 : ℝ) < F := by exact_mod_cast hf
  apply exists_le_of_sum_le (s := A) ⟨z,hz⟩
  rw [sum_const,nsmul_eq_mul]
  have hsum : ((A+A).card : ℝ) ≤ (A.card : ℝ)*A.card := by
    exact_mod_cast (card_add_le (s := A) (t := A))
  refine le_trans ?_ hx
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2*(F : ℝ)^2 by positivity)
  calc
    _ ≤ 2*(F : ℝ)^2*((A.card : ℝ)*(4*(K*(A.card*A.card : ℝ)))) := by gcongr
    _ = (A.card : ℝ)^3 * h := by unfold h; push_cast; ring
    _ ≤ (A.card : ℝ)^3 * (2 * ∑ b ∈ S, 1/(rank A b : ℝ)) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 2*((A.card : ℝ)^3 * ∑ b ∈ S, 1/(rank A b : ℝ)) := by ring
    _ ≤ _ := by rw [mul_assoc (2 : ℝ)]; exact mul_le_mul_of_nonneg_left mid (by norm_num)

end Tail231

open Tail231 Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Erdos153_erdos_153_R2_H1_R1.H1 := by
  intro D₀ K M₀
  let D := D₀+1
  let M := M₀+1
  have hd : 0 < D := Nat.succ_pos _
  have hm : 0 < M := Nat.succ_pos _
  let H := fun T => height K T D M
  choose L hL using (fun T => band_top (H T) T)
  let P := fun T => 8*(D*(L T*M))
  obtain ⟨N,hN⟩ := choose_scale P L D
  refine ⟨N,N,?_⟩
  intro A h hn sid diam z q r R dense
  have hp := card_pos.mpr h
  have hz : z ∈ A := max'_mem A h
  have top : ∀ a ∈ A, a ≤ z := fun a ha => le_max' A a ha
  have wide : ∀ a ∈ A, z-a < D*A.card^2 := by
    intro a ha
    have hu := (Nat.sub_le_sub_left (min'_le A a ha) z).trans diam
    exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (by positivity))
  obtain ⟨T,ht,hb,hs⟩ := hN A z hp hn sid top wide
  have hden : Density A z (L T) M := by
    intro b hb' hc
    exact (dense b hb' (hc.trans (Nat.mul_le_mul_right _ hb))).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨C,k,U,hc,hk,hcut,hmax,sub,size,band⟩ := hL T A z _ (hb.trans hn) top wide
  have hf : 0 < factor T D M C := by unfold factor; positivity
  apply accumulate (K := K) hz hk hf hmax
  intro b ha hi
  have hx := hcut.trans (Nat.mul_le_mul_left _ (mem_Ico.mp hi).1)
  have hg := gain hp ht sid top wide hs hden ha hx sub size (band b ha hi)
  obtain ⟨hq,hr,_⟩ := twice_bound hden ha (top _ ha) hx
  refine ⟨?_, weighted A (fun d => jump A z d b) hp hq hr hg⟩
  intro he
  have ht' := hden b ha hx
  rw [he, Nat.sub_self, mul_zero] at ht'
  subst b
  exact (Nat.mul_pos hp hq).not_ge ht'

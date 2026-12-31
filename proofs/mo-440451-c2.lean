import OMAStatements.S_mo_440451_c2

-- Credit: @pankajarm
-- The theorem and relative embedding scheme are due to R. Krauthgamer and J. R. Lee,
-- The intrinsic dimensionality of graphs, Combinatorica 27 (2007), Theorems 4.2 and 5.5.
-- Growing regions follow Awerbuch (1985) and Linial and Saks (1993).
-- The compactness argument extends the finite result. Only this Lean proof is claimed.

namespace OMA.S_mo_440451_c2

universe u

open SimpleGraph

def Growth {V : Type u} (ρ : ℕ) (G : SimpleGraph V) : Prop :=
  ∀ (v : V) (r : ℕ), 2 ≤ r → {w | G.dist v w ≤ r}.Finite ∧ {w | G.dist v w ≤ r}.ncard ≤ r ^ ρ

/-- If every step had larger relative growth, the total growth would reach `2 ^ r`. -/
lemma slow_step (r : ℕ) (hr : 0 < r) (a : ℕ → ℕ) (ha : 1 ≤ a 0)
    (hb : a (r ^ 2) < 2 ^ r) :
    ∃ k < r ^ 2, r * a (k + 1) ≤ (r + 1) * a k := by
  by_contra! h
  have hmul : ∀ n ≤ r ^ 2, (r + 1) ^ n ≤ r ^ n * a n := by
    intro n hn
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ (r ^ n * a n) * (r + 1) := Nat.mul_le_mul_right _ (ih (by omega))
        _ = r ^ n * ((r + 1) * a n) := by ring
        _ ≤ r ^ n * (r * a (n + 1)) := Nat.mul_le_mul_left _ (h n hn).le
        _ = _ := by ring
  have hlin : ∀ n : ℕ, (r + n) * r ^ n ≤ r * (r + 1) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ (r + n) * r ^ n * (r + 1) := by
          nlinarith [Nat.zero_le (n * r ^ n)]
        _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ih
  have hdouble : 2 * r ^ r ≤ (r + 1) ^ r := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = (r + r) * r ^ r := by ring
      _ ≤ _ := hlin r
  have hpow : 2 ^ r * r ^ (r ^ 2) ≤ (r + 1) ^ (r ^ 2) := by
    rw [sq, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left hdouble _
  have hlt := (Nat.mul_lt_mul_of_pos_left hb (pow_pos hr (r ^ 2)))
  rw [mul_comm _ (2 ^ r)] at hlt
  exact (hlt.trans_le hpow).not_ge (hmul _ le_rfl)

/-- The size bound applies also to the portion of a ball in any finite set. -/
lemma local_card {W : Type u} [DecidableEq W] (H : SimpleGraph W) {ρ : ℕ}
    (hρ : Growth ρ H) (U : Finset W) (x : W) (T : ℕ) (hT : 2 ≤ T) :
    (U.filter fun z => H.dist x z ≤ T).card ≤ T ^ ρ := by
  rw [← Set.ncard_coe_finset]
  apply le_trans _ (hρ x T hT).2
  apply Set.ncard_le_ncard _ (hρ x T hT).1
  exact fun z hz => (Finset.mem_filter.mp hz).2

/-- A thin annulus can be charged to the whole outer region in a slightly larger ball. -/
lemma charge_region {W : Type u} [DecidableEq W] (H : SimpleGraph W) (hH : H.Connected)
    (r R : ℕ) (A L : Finset W) (hL : L ⊆ A) (hc : r * L.card ≤ A.card)
    (hd : ∀ y ∈ A, ∀ z ∈ A, H.dist y z ≤ R) (x : W) (T : ℕ) :
    r * (L.filter fun z => H.dist x z ≤ T).card ≤
      (A.filter fun z => H.dist x z ≤ T + R).card := by
  by_cases he : (L.filter fun z => H.dist x z ≤ T).Nonempty
  · obtain ⟨y, hy⟩ := he
    obtain ⟨hyL, hyT⟩ := Finset.mem_filter.mp hy
    refine (Nat.mul_le_mul_left r (Finset.card_filter_le _ _)).trans (hc.trans ?_)
    apply Finset.card_le_card
    intro z hz
    exact Finset.mem_filter.mpr ⟨hz, (hH.dist_triangle (u := x) (v := y) (w := z)).trans
      (Nat.add_le_add hyT (hd y (hL hyL) z hz))⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, mul_zero]
    exact Nat.zero_le _

/-- Collapse one saturated region and retain the old equivalence on its complement. -/
def joinRegion {W : Type u} (C : Set W) (P : Setoid W) : Setoid W where
  r x y := (x ∈ C ∧ y ∈ C) ∨ (x ∉ C ∧ y ∉ C ∧ P.r x y)
  iseqv := by
    constructor
    · intro x
      by_cases hx : x ∈ C
      · exact Or.inl ⟨hx, hx⟩
      · exact Or.inr ⟨hx, hx, P.iseqv.refl x⟩
    · rintro x y (⟨hx, hy⟩ | ⟨hx, hy, h⟩)
      · exact Or.inl ⟨hy, hx⟩
      · exact Or.inr ⟨hy, hx, P.iseqv.symm h⟩
    · rintro x y z (⟨hx, hy⟩ | ⟨hx, hy, h⟩) (⟨hy', hz⟩ | ⟨hy', hz, h'⟩)
      · exact Or.inl ⟨hx, hz⟩
      · exact (hy' hy).elim
      · exact (hy hy').elim
      · exact Or.inr ⟨hx, hz, P.iseqv.trans h h'⟩


/-- Recursive construction with a reserved domain for the remaining balls. -/
lemma region_layer {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hH : H.Connected)
    (ρ r : ℕ) (hρ : Growth ρ H) (hr : 14 ≤ r) (hexp : (7 * r ^ 3) ^ ρ < 2 ^ r)
    (Q : Setoid W) (hQ : ∀ x y, Q.r x y → H.dist x y ≤ r) (U : Finset W)
    (V : Set W) (hV : ∀ x y, Q.r x y → x ∈ V → y ∈ V)
    (hU : ∀ u ∈ U, ∀ y, H.dist u y ≤ 3 * r → y ∈ V) :
    ∃ (P : Setoid W) (U' : Finset W), Q ≤ P ∧ (∀ x y, P.r x y → H.dist x y ≤ r ^ 4) ∧ U' ⊆ U ∧
      (∀ u ∈ U, u ∉ U' → ∀ y, H.dist u y ≤ 3 * r → P.r u y) ∧
      (∀ x T, r * (U'.filter fun z => H.dist x z ≤ T).card ≤
        (U.filter fun z => H.dist x z ≤ T + 14 * r ^ 3).card) ∧
      (∀ x y, P.r x y → x ∈ V → y ∈ V) := by
  classical
  have hrpos : 0 < r := by omega
  have hR : 14 * r ^ 3 ≤ r ^ 4 := by
    rw [pow_succ r 3, mul_comm (r ^ 3) r]
    exact Nat.mul_le_mul_right _ hr
  revert V hV hU
  refine Finset.strongInductionOn U ?_
  intro U ih V hV hU
  by_cases he : U.Nonempty
  · obtain ⟨v, hv⟩ := he
    let B (i : ℕ) := U.filter fun z => H.dist v z ≤ i * (7 * r)
    have hzero : 1 ≤ (B 0).card :=
      Finset.card_pos.mpr ⟨v, by simp [B, hv]⟩
    have hlarge : (B (r ^ 2)).card < 2 ^ r := by
      have hb : 2 ≤ 7 * r ^ 3 := by
        have : 1 ≤ r ^ 3 := pow_pos hrpos 3
        omega
      unfold B
      rw [show r ^ 2 * (7 * r) = 7 * r ^ 3 by ring]
      exact (local_card H hρ U v _ hb).trans_lt hexp
    obtain ⟨k, hk, hg⟩ := slow_step r (by omega) (fun i => (B i).card) hzero hlarge
    let b := k * (7 * r)
    let A := B (k + 1)
    let L := A \ B k
    let U₁ := U \ A
    have hA : A ⊆ U := Finset.filter_subset _ _
    have hkA : B k ⊆ A := by
      intro z hz
      obtain ⟨hzU, hzB⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzU, hzB.trans (Nat.mul_le_mul_right _ (by omega))⟩
    have hL : r * L.card ≤ A.card := by
      have hsum : L.card + (B k).card = A.card := Finset.card_sdiff_add_card_eq_card hkA
      change r * A.card ≤ (r + 1) * (B k).card at hg
      rw [← hsum, mul_add, add_mul] at hg
      omega
    have hb : b + 7 * r ≤ 7 * r ^ 3 := by
      calc
        _ = (k + 1) * (7 * r) := by unfold b; ring
        _ ≤ r ^ 2 * (7 * r) := Nat.mul_le_mul_right _ hk
        _ = _ := by ring
    have hdiam : ∀ y ∈ A, ∀ z ∈ A, H.dist y z ≤ 14 * r ^ 3 := by
      intro y hy z hz
      have hy' := (Finset.mem_filter.mp hy).2
      have hz' := (Finset.mem_filter.mp hz).2
      have ht := hH.dist_triangle (u := y) (v := v) (w := z)
      rw [dist_comm (u := y) (v := v)] at ht
      rw [add_mul, one_mul] at hy' hz'
      unfold b at hb
      omega
    let C : Set W := {y | y ∈ V ∧ ∃ z, Q.r y z ∧ H.dist v z ≤ b + 3 * r}
    have hC : ∀ y ∈ C, H.dist v y ≤ b + 4 * r := by
      rintro y ⟨_, z, hyz, hz⟩
      have ht := hH.dist_triangle (u := v) (v := z) (w := y)
      have hd := hQ z y (Q.iseqv.symm hyz)
      omega
    have hsat : ∀ x y, Q.r x y → x ∈ C → y ∈ C := by
      rintro x y hxy ⟨hx, z, hxz, hz⟩
      exact ⟨hV x y hxy hx, z, Q.iseqv.trans (Q.iseqv.symm hxy) hxz, hz⟩
    have hV₁ : ∀ x y, Q.r x y → x ∈ V \ C → y ∈ V \ C := by
      rintro x y hxy ⟨hx, hxc⟩
      exact ⟨hV x y hxy hx, fun hy => hxc (hsat y x (Q.iseqv.symm hxy) hy)⟩
    have hU₁ : ∀ u ∈ U₁, ∀ y, H.dist u y ≤ 3 * r → y ∈ V \ C := by
      intro u hu y hy
      obtain ⟨huU, huA⟩ := Finset.mem_sdiff.mp hu
      refine ⟨hU u huU y hy, fun hyC => huA (Finset.mem_filter.mpr ⟨huU, ?_⟩)⟩
      have ht := hH.dist_triangle (u := v) (v := y) (w := u)
      rw [dist_comm (u := y) (v := u)] at ht
      have hd := hC y hyC
      rw [add_mul, one_mul]
      unfold b at hd
      omega
    have hsub : U₁ ⊂ U := by
      refine ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp (h hv)).2 ?_⟩
      exact Finset.mem_filter.mpr ⟨hv, by simp⟩
    obtain ⟨P₁, U', hle, hd, hs, hp, hl, hclosed⟩ := ih U₁ hsub (V \ C) hV₁ hU₁
    refine ⟨joinRegion C P₁, U' ∪ L, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y hxy
      by_cases hx : x ∈ C
      · exact Or.inl ⟨hx, hsat x y hxy hx⟩
      · exact Or.inr ⟨hx, fun hy => hx (hsat y x (Q.iseqv.symm hxy) hy), hle hxy⟩
    · intro x y hxy
      rcases hxy with ⟨hx, hy⟩ | ⟨_, _, hxy⟩
      · have ht := hH.dist_triangle (u := x) (v := v) (w := y)
        rw [dist_comm (u := x) (v := v)] at ht
        have hx' := hC x hx
        have hy' := hC y hy
        calc
          H.dist x y ≤ 14 * r ^ 3 := by omega
          _ ≤ r ^ 4 := hR
      · exact hd x y hxy
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact (Finset.mem_sdiff.mp (hs hz)).1
      · exact hA (Finset.mem_sdiff.mp hz).1
    · intro u hu hnot y hy
      by_cases huA : u ∈ A
      · have huB : u ∈ B k := by
          by_contra h
          exact hnot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huA, h⟩))
        have hu' : H.dist v u ≤ b := (Finset.mem_filter.mp huB).2
        have ht := hH.dist_triangle (u := v) (v := u) (w := y)
        exact Or.inl ⟨⟨hU u hu u (by simp), u, Q.iseqv.refl u, by omega⟩,
          ⟨hU u hu y hy, y, Q.iseqv.refl y, by omega⟩⟩
      · have hu₁ : u ∈ U₁ := Finset.mem_sdiff.mpr ⟨hu, huA⟩
        exact Or.inr ⟨(hU₁ u hu₁ u (by simp)).2, (hU₁ u hu₁ y hy).2,
          hp u hu₁ (fun h => hnot (Finset.mem_union_left _ h)) y hy⟩
    · intro x T
      let f := fun z => H.dist x z ≤ T + 14 * r ^ 3
      have hdis : Disjoint (U₁.filter f) (A.filter f) := by
        refine Finset.disjoint_left.mpr fun z hz hz' => ?_
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 (Finset.mem_filter.mp hz').1
      have hsum : (U₁.filter f).card + (A.filter f).card ≤ (U.filter f).card := by
        rw [← Finset.card_union_of_disjoint hdis]
        apply Finset.card_le_card
        intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨hz₁, hzT⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz₁).1, hzT⟩
        · obtain ⟨hzA, hzT⟩ := Finset.mem_filter.mp hz
          exact Finset.mem_filter.mpr ⟨hA hzA, hzT⟩
      rw [Finset.filter_union]
      refine (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans ?_
      rw [mul_add]
      exact (Nat.add_le_add (hl x T)
        (charge_region H hH r _ A L Finset.sdiff_subset hL hdiam x T)).trans hsum
    · intro x y hxy hx
      rcases hxy with ⟨_, hy⟩ | ⟨hxC, _, hxy⟩
      · exact hy.1
      · exact (hclosed x y hxy ⟨hx, hxC⟩).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨Q, ∅, le_rfl, fun x y h => (hQ x y h).trans (by
      have := Nat.mul_le_mul_left r (show 1 ≤ r ^ 3 from pow_pos hrpos 3)
      rw [pow_succ r 3, mul_comm (r ^ 3) r]
      rw [mul_one] at this
      exact this), Finset.Subset.refl _, by simp, by simp, hV⟩


/-- One layer, by growing regions. `Q` is a partition with classes of weak diameter at most `r`, and `U` is the
set of vertices still to be padded. The new layer `P` is coarser than `Q`, its classes have weak diameter at most
`r ^ 4`, and the vertices `U'` of `U` that it does not pad are, near every vertex, fewer by the factor `r`. -/
theorem one_layer {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hH : H.Connected)
    (ρ r : ℕ) (hρ : Growth ρ H) (hr : 14 ≤ r) (hexp : (7 * r ^ 3) ^ ρ < 2 ^ r)
    (Q : Setoid W) (hQ : ∀ x y, Q.r x y → H.dist x y ≤ r) (U : Finset W) :
    ∃ (P : Setoid W) (U' : Finset W), Q ≤ P ∧ (∀ x y, P.r x y → H.dist x y ≤ r ^ 4) ∧ U' ⊆ U ∧
      (∀ u ∈ U, u ∉ U' → ∀ y, H.dist u y ≤ 3 * r → P.r u y) ∧
      (∀ x T, r * (U'.filter fun z => H.dist x z ≤ T).card ≤
        (U.filter fun z => H.dist x z ≤ T + 14 * r ^ 3).card) := by
  obtain ⟨P, U', hle, hd, hs, hp, hl, _⟩ :=
    region_layer H hH ρ r hρ hr hexp Q hQ U Set.univ (by simp) (by simp)
  exact ⟨P, U', hle, hd, hs, hp, hl⟩


/-- Choose a single threshold for the polynomial bound and the total radius increase. -/
lemma layer_threshold (ρ : ℕ) : ∃ r₀ : ℕ, ∀ r ≥ r₀,
    14 * (4 * ρ + 1) ≤ r ∧ (7 * r ^ 3) ^ ρ < 2 ^ r := by
  have ho := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (3 * ρ) (r := 2) (by norm_num)
  have hc : 0 < (1 : ℝ) / (2 * 7 ^ ρ) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ho.bound hc)
  refine ⟨max (14 * (4 * ρ + 1)) N, fun r hr => ⟨le_trans (le_max_left _ _) hr, ?_⟩⟩
  have h := hN r (le_trans (le_max_right _ _) hr)
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (r : ℝ) ^ (3 * ρ)),
    abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ r)] at h
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  have hpow : (7 * (r : ℝ) ^ 3) ^ ρ < 2 ^ r := by
    rw [mul_pow, ← pow_mul]
    have hp : 0 < (2 : ℝ) ^ r := by positivity
    linarith
  exact_mod_cast hpow


/-- The decompositions, already nested over given partitions. -/
theorem padded_nested (ρ : ℕ) : ∃ r₀ m : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W), H.Connected → Growth ρ H → ∀ r : ℕ, r₀ ≤ r →
    ∀ Q : Fin m → Setoid W, (∀ j u v, (Q j).r u v → H.dist u v ≤ r) →
    ∃ P : Fin m → Setoid W, (∀ j, Q j ≤ P j) ∧
      (∀ j u v, (P j).r u v → H.dist u v ≤ r ^ 4) ∧
      (∀ u, ∃ j, ∀ v, H.dist u v ≤ 3 * r → (P j).r u v) := by
  obtain ⟨r₀, h₀⟩ := layer_threshold ρ
  let m := 4 * ρ + 1
  refine ⟨r₀, m, ?_⟩
  intro W _ _ H hH hρ r hr Q hQ
  obtain ⟨hm, hexp⟩ := h₀ r hr
  change 14 * m ≤ r at hm
  have hmpos : 1 ≤ m := by unfold m; omega
  have hr' : 14 ≤ r := by omega
  classical
  let Q' : ℕ → Setoid W := fun n => if h : n < m then Q ⟨n, h⟩ else ⊥
  have hQ' : ∀ n x y, (Q' n).r x y → H.dist x y ≤ r := by
    intro n x y
    unfold Q'
    by_cases hn : n < m
    · rw [dif_pos hn]
      exact hQ _ x y
    · rw [dif_neg hn]
      intro h
      change x = y at h
      simp [h]
  choose P F hle hd hs hp hl using
    fun n U => one_layer H hH ρ r hρ hr' hexp (Q' n) (hQ' n) U
  let U : ℕ → Finset W := Nat.rec Finset.univ F
  have hbound : ∀ n x T, r ^ n * ((U n).filter fun z => H.dist x z ≤ T).card ≤
      (Finset.univ.filter fun z => H.dist x z ≤ T + 14 * r ^ 3 * n).card := by
    intro n
    induction n with
    | zero => simp [U]
    | succ n ih =>
      intro x T
      rw [pow_succ, mul_assoc]
      calc
        _ ≤ r ^ n * ((U n).filter fun z => H.dist x z ≤ T + 14 * r ^ 3).card :=
          Nat.mul_le_mul_left _ (hl n (U n) x T)
        _ ≤ _ := by
          rw [show T + 14 * r ^ 3 * (n + 1) = T + 14 * r ^ 3 + 14 * r ^ 3 * n by ring]
          exact ih x _
  have hempty : ∀ x, x ∉ U m := by
    intro x hx
    have ha : 1 ≤ ((U m).filter fun z => H.dist x z ≤ 0).card :=
      Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    have hR : 2 ≤ 0 + 14 * r ^ 3 * m := by
      have hp' : 1 ≤ r ^ 3 := pow_pos (show 0 < r by omega) 3
      rw [zero_add, mul_right_comm]
      exact (show 2 ≤ 14 * m by omega).trans (by simpa using Nat.mul_le_mul_left (14 * m) hp')
    have hR' : 0 + 14 * r ^ 3 * m ≤ r ^ 4 := by
      rw [zero_add, mul_right_comm, pow_succ r 3, mul_comm (r ^ 3) r]
      exact Nat.mul_le_mul_right _ hm
    have hlt : (r ^ 4) ^ ρ < r ^ m := by
      rw [← pow_mul]
      exact pow_lt_pow_right₀ (by omega) (by unfold m; omega)
    have h' := (Nat.mul_le_mul_left (r ^ m) ha).trans_lt
      ((hbound m x 0).trans_lt ((local_card H hρ Finset.univ x _ hR).trans_lt
        ((Nat.pow_le_pow_left hR' ρ).trans_lt hlt)))
    rw [mul_one] at h'
    exact (lt_irrefl _ h')
  refine ⟨fun j => P j (U j), ?_, fun j => hd j (U j), ?_⟩
  · intro j
    simpa only [Q', dif_pos j.isLt, Fin.eta] using hle j (U j)
  · intro x
    have hex : ∀ n, x ∉ U n → ∃ j < n, x ∈ U j ∧ x ∉ U (j + 1) := by
      intro n
      induction n with
      | zero => simp [U]
      | succ n ih =>
        intro hn
        rcases Classical.em (x ∈ U n) with hx | hx
        · exact ⟨n, Nat.lt_succ_self _, hx, hn⟩
        · obtain ⟨j, hj, hjx, hjx'⟩ := ih hx
          exact ⟨j, by omega, hjx, hjx'⟩
    obtain ⟨j, hj, hjx, hjx'⟩ := hex m (hempty x)
    exact ⟨⟨j, hj⟩, hp j (U j) x hjx hjx'⟩


-- the packing bound and the compactness argument.
theorem growth_of_separatedEdgeContraction {V : Type u} (G : SimpleGraph V)
    (hG : G.Connected) (h : SeparatedEdgeContraction G) : PolynomialGrowth G := by
  classical
  obtain ⟨D, f, ε, hε, hsep, hedge⟩ := h
  -- the map moves the ends of a walk by at most its length
  have hwalk : ∀ {a b : V} (p : G.Walk a b), dist (f a) (f b) ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a b c h q ih =>
      simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
      linarith [dist_triangle (f a) (f b) (f c), hedge a b h]
  have hdist : ∀ a b : V, dist (f a) (f b) ≤ G.dist a b := fun a b => by
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    rw [← hp]
    exact hwalk p
  -- grid of mesh `1 / s` in each coordinate
  set s : ℝ := (D + 1) / ε with hs
  have hs0 : 0 < s := by positivity
  set c : ℕ := 2 * ⌈s⌉₊ + 3 with hc
  refine ⟨c ^ D, D, fun v R => ?_⟩
  set M : ℕ := ⌈(R : ℝ) * s⌉₊ + 1 with hM
  set T : Finset (Fin D → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) M with hT
  set g : V → (Fin D → ℤ) := fun w i => ⌊(f w i - f v i) * s⌋ with hg
  have hRs : (R : ℝ) * s ≤ (M : ℝ) - 1 := by
    rw [hM]
    push_cast
    linarith [Nat.le_ceil ((R : ℝ) * s)]
  have hmaps : ∀ w ∈ {w | G.dist v w ≤ R}, g w ∈ (T : Set (Fin D → ℤ)) := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    rw [Finset.mem_coe, hT, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have h1 : |f w i - f v i| ≤ R := by
      have h2 := PiLp.dist_apply_le (f w) (f v) i
      rw [Real.dist_eq] at h2
      have h3 := hdist v w
      rw [dist_comm (f w) (f v)] at h2
      have h4 : ((G.dist v w : ℕ) : ℝ) ≤ R := by exact_mod_cast hw
      linarith
    obtain ⟨h1l, h1r⟩ := abs_le.mp h1
    have hlo : -(R : ℝ) * s ≤ (f w i - f v i) * s := mul_le_mul_of_nonneg_right h1l hs0.le
    have hhi : (f w i - f v i) * s ≤ (R : ℝ) * s := mul_le_mul_of_nonneg_right h1r hs0.le
    constructor
    · apply Int.le_floor.mpr
      push_cast
      linarith
    · apply Int.floor_le_iff.mpr
      push_cast
      linarith
  have hinj : Set.InjOn g {w | G.dist v w ≤ R} := by
    intro a _ b _ hab
    by_contra hne
    have hfar := hsep a b hne
    have hcoord : ∀ i, |f a i - f b i| < ε / (D + 1) := by
      intro i
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun hab i)
      rw [← sub_mul, sub_sub_sub_cancel_right, abs_mul, abs_of_pos hs0] at h1
      rw [lt_div_iff₀ (by positivity)]
      rw [hs, mul_div_assoc'] at h1
      rwa [div_lt_one hε] at h1
    have hclose : dist (f a) (f b) < ε := by
      rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε]
      calc ∑ i, dist (f a i) (f b i) ^ 2 ≤ ∑ _i : Fin D, (ε / (D + 1)) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [Real.dist_eq]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i).le 2
        _ = D * (ε / (D + 1)) ^ 2 := by simp
        _ < ε ^ 2 := by
          rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
          have hpos : 0 < ε ^ 2 * ((D : ℝ) ^ 2 + D + 1) := by positivity
          nlinarith [hpos]
    linarith
  have hfinT : (T : Set (Fin D → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hfinT.subset (Set.image_subset_iff.mpr hmaps)) hinj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn g hmaps hinj hfinT).trans ?_
  rw [Set.ncard_coe_finset, hT, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Int.card_Icc, ← mul_pow]
  apply Nat.pow_le_pow_left
  have hM2 : ⌈(R : ℝ) * s⌉₊ ≤ R * ⌈s⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil s) (Nat.cast_nonneg R)
  have : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [this, hc]
  nlinarith

theorem abs_sub_le_length {W : Type*} {H : SimpleGraph W} {D : ℕ} (φ : W → (Fin D → ℤ))
    (hφ : ∀ u v, H.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1) {u v : W} (p : H.Walk u v) (i : Fin D) :
    |φ u i - φ v i| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    have h1 := hφ a b h i
    have h2 : |φ a i - φ c i| ≤ |φ a i - φ b i| + |φ b i - φ c i| := abs_sub_le _ _ _
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem compactness (ρ D : ℕ)
    (hF : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → Growth ρ H → ∃ φ : W → (Fin D → ℤ), Function.Injective φ ∧
        ∀ u v, H.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1)
    {V : Type u} (G : SimpleGraph V) (hG : G.Connected) (hρ : Growth ρ G) :
    ∃ φ : V → (Fin D → ℤ), Function.Injective φ ∧
      ∀ u v, G.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1 := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  set B : ℕ → Set V := fun n => {w | G.dist v₀ w ≤ n} with hB
  have hv₀ : ∀ n, v₀ ∈ B n := fun n => by simp [hB]
  have hBfin : ∀ n, (B n).Finite := fun n =>
    (hρ v₀ (n + 2) (by omega)).1.subset (fun w hw => by simp only [hB, Set.mem_ofPred_eq] at hw ⊢; omega)
  -- vertices of a walk from `v₀` are no farther than its length
  have hsupp : ∀ {w : V} (p : G.Walk v₀ w) (x : V), x ∈ p.support → G.dist v₀ x ≤ p.length :=
    fun p x hx => (dist_le (p.takeUntil x hx)).trans (p.length_takeUntil_le_length hx)
  -- a shortest walk from `v₀` stays in the ball
  have hlift : ∀ n (w : V) (hw : w ∈ B n),
      ∃ p : (G.induce (B n)).Walk ⟨v₀, hv₀ n⟩ ⟨w, hw⟩, p.length ≤ G.dist v₀ w := by
    intro n w hw
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v₀ w
    have hs : ∀ x ∈ p.support, x ∈ B n := fun x hx => by
      have := hsupp p x hx
      simp only [hB, Set.mem_ofPred_eq] at hw ⊢
      omega
    refine ⟨p.induce (B n) hs, ?_⟩
    have := congrArg Walk.length (Walk.map_induce p hs)
    rw [Walk.length_map] at this
    exact (this.trans hp).le
  have hconn : ∀ n, (G.induce (B n)).Connected := fun n => by
    rw [connected_iff_exists_forall_reachable]
    exact ⟨⟨v₀, hv₀ n⟩, fun x => by
      obtain ⟨p, -⟩ := hlift n x.1 x.2
      exact ⟨p⟩⟩
  have hdist : ∀ n (x y : B n), G.dist x.1 y.1 ≤ (G.induce (B n)).dist x y := fun n x y => by
    obtain ⟨p, hp⟩ := (hconn n).exists_walk_length_eq_dist x y
    rw [← hp, ← Walk.length_map (Embedding.induce (B n)).toHom]
    exact dist_le _
  have hgrowth : ∀ n, Growth ρ (G.induce (B n)) := fun n x r hr => by
    have : Finite (B n) := (hBfin n).to_subtype
    refine ⟨Set.toFinite _, ?_⟩
    refine le_trans ?_ (hρ x.1 r hr).2
    refine Set.ncard_le_ncard_of_injOn Subtype.val (fun y hy => ?_) Subtype.val_injective.injOn
      (hρ x.1 r hr).1
    simp only [Set.mem_ofPred_eq] at hy ⊢
    exact (hdist n x y).trans hy
  -- finite maps, translated so that `v₀` goes to `0`
  have hφ : ∀ n, ∃ φ : B n → (Fin D → ℤ), Function.Injective φ ∧
      ∀ u v, (G.induce (B n)).Adj u v → ∀ i, |φ u i - φ v i| ≤ 1 := fun n =>
    @hF (B n) (hBfin n).fintype (Classical.decEq _) (G.induce (B n)) (Classical.decRel _)
      (hconn n) (hgrowth n)
  choose φ hφi hφa using hφ
  let ψ : ℕ → V → (Fin D → ℤ) := fun n w =>
    if h : w ∈ B n then φ n ⟨w, h⟩ - φ n ⟨v₀, hv₀ n⟩ else 0
  have hψ : ∀ n w (h : w ∈ B n), ψ n w = φ n ⟨w, h⟩ - φ n ⟨v₀, hv₀ n⟩ := fun n w h => by
    simp only [ψ, dif_pos h]
  -- the compact set of maps bounded by the distance to `v₀`
  let K : Set (V → (Fin D → ℤ)) :=
    Set.univ.pi fun v => Set.univ.pi fun _ => Set.Icc (-(G.dist v₀ v : ℤ)) (G.dist v₀ v)
  have hK : IsCompact K :=
    isCompact_univ_pi fun v => isCompact_univ_pi fun _ => (Set.finite_Icc _ _).isCompact
  let t : V × V → Set (V → (Fin D → ℤ)) := fun q =>
    {f | (q.1 ≠ q.2 → f q.1 ≠ f q.2) ∧ (G.Adj q.1 q.2 → ∀ i, |f q.1 i - f q.2 i| ≤ 1)}
  have ht : ∀ q, IsClosed (t q) := fun q => by
    have hc : Continuous fun f : V → (Fin D → ℤ) => (f q.1, f q.2) :=
      (continuous_apply q.1).prodMk (continuous_apply q.2)
    exact (isClosed_discrete
      {z : (Fin D → ℤ) × (Fin D → ℤ) | (q.1 ≠ q.2 → z.1 ≠ z.2) ∧
        (G.Adj q.1 q.2 → ∀ i, |z.1 i - z.2 i| ≤ 1)}).preimage hc
  have hfin : ∀ s : Finset (V × V), (K ∩ ⋂ q ∈ s, t q).Nonempty := by
    intro s
    let n := s.sup fun q => max (G.dist v₀ q.1) (G.dist v₀ q.2)
    have hn : ∀ q ∈ s, q.1 ∈ B n ∧ q.2 ∈ B n := fun q hq => by
      have := Finset.le_sup (f := fun q => max (G.dist v₀ q.1) (G.dist v₀ q.2)) hq
      simp only [hB, Set.mem_ofPred_eq]
      exact ⟨le_trans (le_max_left _ _) this, le_trans (le_max_right _ _) this⟩
    refine ⟨ψ n, ?_, ?_⟩
    · intro v _ i _
      by_cases hv : v ∈ B n
      · rw [hψ n v hv]
        obtain ⟨p, hp⟩ := hlift n v hv
        have h1 := abs_sub_le_length (φ n) (hφa n) p i
        rw [abs_sub_comm] at h1
        have h2 : (p.length : ℤ) ≤ G.dist v₀ v := by exact_mod_cast hp
        simp only [Pi.sub_apply, Set.mem_Icc]
        constructor <;> linarith [abs_le.mp (h1.trans h2)]
      · simp only [ψ, dif_neg hv, Pi.zero_apply, Set.mem_Icc]
        constructor <;> omega
    · simp only [Set.mem_iInter]
      intro q hq
      obtain ⟨h1, h2⟩ := hn q hq
      refine ⟨fun hne heq => ?_, fun hadj i => ?_⟩
      · rw [hψ n _ h1, hψ n _ h2, sub_left_inj] at heq
        exact hne (congrArg Subtype.val (hφi n heq))
      · rw [hψ n _ h1, hψ n _ h2]
        simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
        exact hφa n ⟨q.1, h1⟩ ⟨q.2, h2⟩ (by simpa using hadj) i
  obtain ⟨f, -, hf⟩ := hK.inter_iInter_nonempty t ht hfin
  simp only [Set.mem_iInter] at hf
  refine ⟨f, fun a b hab => ?_, fun a b hadj => (hf (a, b)).2 hadj⟩
  by_contra hne
  exact (hf (a, b)).1 hne hab

/-- Greedy colouring: a symmetric relation in which every vertex has fewer than `Δ` partners has a
proper colouring with `Δ` colours. -/
theorem greedy_coloring {W : Type*} [Fintype W] (E : W → W → Prop) (Δ : ℕ)
    (hirr : ∀ x, ¬ E x x) (hsymm : ∀ x y, E x y → E y x) (hdeg : ∀ x, {y | E x y}.ncard < Δ) :
    ∃ col : W → Fin Δ, ∀ x y, E x y → col x ≠ col y := by
  classical
  have key : ∀ S : Finset W, ∃ col : W → Fin Δ, ∀ x ∈ S, ∀ y ∈ S, E x y → col x ≠ col y := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      by_cases hΔ : Δ = 0
      · exact ⟨fun x => absurd (hdeg x) (by omega), by simp⟩
      · exact ⟨fun _ => ⟨0, by omega⟩, by simp⟩
    | @insert a S haS ih =>
      obtain ⟨col, hcol⟩ := ih
      have hcard : ((S.filter (E a)).image col).card < (Finset.univ : Finset (Fin Δ)).card := by
        refine lt_of_le_of_lt Finset.card_image_le ?_
        rw [Finset.card_univ, Fintype.card_fin]
        refine lt_of_le_of_lt ?_ (hdeg a)
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard (fun y hy => by simp at hy; exact hy.2) (Set.toFinite _)
      obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      refine ⟨Function.update col a c, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy (hirr _)
      · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact haS hy)]
        intro h
        exact hc (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hxy⟩, h.symm⟩)
      · rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact haS hx)]
        intro h
        exact hc (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hsymm _ _ hxy⟩, h⟩)
      · rw [Function.update_of_ne (by rintro rfl; exact haS hx),
          Function.update_of_ne (by rintro rfl; exact haS hy)]
        exact hcol x hx y hy hxy
  obtain ⟨col, hcol⟩ := key Finset.univ
  exact ⟨col, fun x y hxy => hcol x (Finset.mem_univ _) y (Finset.mem_univ _) hxy⟩

/-- Depth with respect to a partition `J` coarser than `q`: `Deep (t+1) x` says that every
neighbour of the `q`-class of `x` is in the `J`-class of `x` and has depth `t`. -/
def Deep {W : Type*} (H : SimpleGraph W) (q J : Setoid W) : ℕ → W → Prop
  | 0, _ => True
  | t + 1, x => ∀ x' y, q.r x x' → H.Adj x' y → J.r x y ∧ Deep H q J t y

section Deep

variable {W : Type*} (H : SimpleGraph W) (q J : Setoid W)

theorem deep_succ_imp : ∀ (t : ℕ) (x : W), Deep H q J (t + 1) x → Deep H q J t x
  | 0, _, _ => trivial
  | t + 1, _, h => fun x' y hx' hy => ⟨(h x' y hx' hy).1, deep_succ_imp t y (h x' y hx' hy).2⟩

theorem deep_mono {s t : ℕ} (hst : s ≤ t) (x : W) (h : Deep H q J t x) : Deep H q J s x := by
  induction hst with
  | refl => exact h
  | step _ ih => exact ih (deep_succ_imp H q J _ x (by assumption))

theorem deep_congr (hqJ : q ≤ J) : ∀ (t : ℕ) (x x₂ : W), q.r x x₂ → Deep H q J t x →
    Deep H q J t x₂
  | 0, _, _, _, _ => trivial
  | t + 1, x, x₂, hx, h => fun x' y hx' hy => by
    have h1 := h x' y (q.iseqv.trans hx hx') hy
    refine ⟨J.iseqv.trans (J.iseqv.symm (Setoid.le_def.mp hqJ hx)) h1.1, h1.2⟩

theorem deep_adj {t : ℕ} {x y : W} (hxy : H.Adj x y) (h : Deep H q J (t + 1) x) :
    Deep H q J t y :=
  (h x y (q.iseqv.refl x) hxy).2

theorem deep_adj_rel {t : ℕ} {x y : W} (hxy : H.Adj x y) (h : Deep H q J (t + 1) x) :
    J.r x y :=
  (h x y (q.iseqv.refl x) hxy).1

theorem deep_of_ball (hH : H.Connected) (δ : ℕ) (hq : ∀ x y, q.r x y → H.dist x y ≤ δ) :
    ∀ (t : ℕ) (x : W) (T : ℕ), t * (δ + 1) ≤ T → (∀ z, H.dist x z ≤ T → J.r x z) →
      Deep H q J t x
  | 0, _, _, _, _ => trivial
  | t + 1, x, T, hT, hball => fun x' y hx' hy => by
    have hxy : H.dist x y ≤ δ + 1 := by
      have h1 := hq x x' hx'
      have h2 : H.dist x' y ≤ 1 := by rw [dist_eq_one_iff_adj.mpr hy]
      have h3 := hH.dist_triangle (u := x) (v := x') (w := y)
      omega
    have hT1 : δ + 1 ≤ T := by nlinarith
    refine ⟨hball y (by omega), ?_⟩
    refine deep_of_ball hH δ hq t y (T - (δ + 1)) (by rw [Nat.le_sub_iff_add_le hT1]; nlinarith) ?_
    intro z hz
    have h3 := hH.dist_triangle (u := x) (v := y) (w := z)
    have hxz : J.r x z := hball z (by omega)
    exact J.iseqv.trans (J.iseqv.symm (hball y (by omega))) hxz

end Deep


section Dep

variable {W : Type*} (H : SimpleGraph W) (q J : Setoid W)

open Classical in
/-- The greatest `t ≤ N` with `Deep t x`. -/
noncomputable def dep (N : ℕ) (x : W) : ℕ := Nat.findGreatest (fun t => Deep H q J t x) N

open Classical in
theorem dep_le (N : ℕ) (x : W) : dep H q J N x ≤ N := Nat.findGreatest_le N

open Classical in
theorem deep_dep (N : ℕ) (x : W) : Deep H q J (dep H q J N x) x :=
  Nat.findGreatest_spec (P := fun t => Deep H q J t x) (Nat.zero_le N) trivial

open Classical in
theorem le_dep {t N : ℕ} {x : W} (ht : t ≤ N) (h : Deep H q J t x) : t ≤ dep H q J N x :=
  Nat.le_findGreatest (P := fun t => Deep H q J t x) ht h

theorem deep_of_le_dep {t N : ℕ} {x : W} (h : t ≤ dep H q J N x) : Deep H q J t x :=
  deep_mono H q J h x (deep_dep H q J N x)

theorem dep_congr (hqJ : q ≤ J) (N : ℕ) {x y : W} (hxy : q.r x y) :
    dep H q J N x = dep H q J N y :=
  le_antisymm (le_dep H q J (dep_le H q J N x) (deep_congr H q J hqJ _ x y hxy (deep_dep H q J N x)))
    (le_dep H q J (dep_le H q J N y)
      (deep_congr H q J hqJ _ y x (q.iseqv.symm hxy) (deep_dep H q J N y)))

theorem dep_adj (N : ℕ) {x y : W} (hxy : H.Adj x y) : dep H q J N x ≤ dep H q J N y + 1 := by
  obtain h | ⟨t, ht⟩ : dep H q J N x = 0 ∨ ∃ t, dep H q J N x = t + 1 := by
    rcases dep H q J N x with _ | t
    · exact Or.inl rfl
    · exact Or.inr ⟨t, rfl⟩
  · omega
  · have h1 : Deep H q J (t + 1) x := ht ▸ deep_dep H q J N x
    have h2 := deep_adj H q J hxy h1
    have h3 := dep_le H q J N x
    have h4 := le_dep H q J (t := t) (N := N) (by omega) h2
    omega

theorem dep_eq_zero (N : ℕ) {x y : W} (hxy : H.Adj x y) (hJ : ¬ J.r x y) :
    dep H q J N x = 0 := by
  by_contra h
  have h1 : Deep H q J 1 x := deep_of_le_dep H q J (N := N) (by omega)
  exact hJ (deep_adj_rel H q J hxy h1)

end Dep

/-- One step of the induction (SHORT-ROUTE.md, B3): from a relative map for `q` to one for the
coarser `P`, separating the new pairs, by counting radius choices class by class. -/
theorem step {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hH : H.Connected)
    (m K s : ℕ) (hs : 2 ≤ s) (q P : Setoid W) (I : Fin m → Setoid W)
    (hqP : q ≤ P) (hqI : ∀ l, q ≤ I l)
    (hq : ∀ x y, q.r x y → H.dist x y ≤ s ^ 4)
    (hI : ∀ l x y, (I l).r x y → H.dist x y ≤ s ^ 32)
    (hIpad : ∀ u, ∃ l, ∀ v, H.dist u v ≤ 3 * s ^ 8 → (I l).r u v)
    (hsize : ∀ x, {y | P.r x y}.ncard ^ 2 < (s + 1) ^ K)
    (φ : Fin m → Fin K → W → ℤ)
    (hE : ∀ l c x y, H.Adj x y → |φ l c x - φ l c y| ≤ 1)
    (hZ : ∀ l c x y, H.Adj x y → ¬ q.r x y → φ l c x = 0) :
    ∃ φ' : Fin m → Fin K → W → ℤ,
      (∀ l c x y, H.Adj x y → |φ' l c x - φ' l c y| ≤ 1) ∧
      (∀ l c x y, H.Adj x y → ¬ P.r x y → φ' l c x = 0) ∧
      (∀ x y, q.r x y → ∀ l c, φ' l c x - φ' l c y = φ l c x - φ l c y) ∧
      (∀ u v, s ^ 32 < H.dist u v → P.r u v → (∀ w, H.dist u w ≤ 3 * s ^ 8 → P.r u w) →
        ∃ l c, φ' l c u ≠ φ' l c v) := by
  classical
  let J : Fin m → Setoid W := fun l => I l ⊓ P
  have hJ : ∀ l x y, (J l).r x y ↔ (I l).r x y ∧ P.r x y := fun l x y => Setoid.inf_iff_and
  have hqJ : ∀ l, q ≤ J l := fun l => le_inf (hqI l) hqP
  let dp : Fin m → W → ℕ := fun l x => dep H q (J l) (s + 1) x
  let rP : W → W := fun x => (@Quotient.mk _ P x).out
  let rI : Fin m → W → W := fun l x => (@Quotient.mk _ (I l) x).out
  have hrP : ∀ x y, P.r x y → rP x = rP y := fun x y h => by
    simp only [rP]
    rw [@Quotient.sound _ P x y h]
  have hrP' : ∀ x, P.r (rP x) x := fun x => @Quotient.mk_out _ P x
  have hrI : ∀ l x y, (I l).r x y → rI l x = rI l y := fun l x y h => by
    simp only [rI]
    rw [@Quotient.sound _ (I l) x y h]
  have hrI' : ∀ l x y, rI l x = rI l y → (I l).r x y := fun l x y h => by
    have h1 := @Quotient.mk_out _ (I l) x
    have h2 := @Quotient.mk_out _ (I l) y
    simp only [rI] at h
    rw [h] at h1
    exact (I l).iseqv.trans ((I l).iseqv.symm h1) h2
  let g : (Fin m × Fin K × W → Fin (s + 1)) → Fin m → Fin K → W → ℤ :=
    fun R l c x => ((dp l x - (R (l, c, rI l x) : ℕ) : ℕ) : ℤ)
  have hgq : ∀ R l c x y, q.r x y → g R l c x = g R l c y := fun R l c x y h => by
    simp only [g, dp]
    rw [dep_congr H q (J l) (hqJ l) (s + 1) h, hrI l x y (Setoid.le_def.mp (hqI l) h)]
  choose lu hlu using hIpad
  -- deep vertices
  have hdeep : ∀ u, (∀ w, H.dist u w ≤ 3 * s ^ 8 → P.r u w) → dp (lu u) u = s + 1 := by
    intro u hu
    have h8 : (s + 1) * (s ^ 4 + 1) ≤ 3 * s ^ 8 := by
      have a1 : s ≤ s ^ 8 := Nat.le_self_pow (by norm_num) s
      have a2 : s ^ 4 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have a3 : s ^ 5 ≤ s ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have a4 : 1 ≤ s ^ 8 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hd := deep_of_ball H q (J (lu u)) hH (s ^ 4) hq (s + 1) u (3 * s ^ 8) h8
      (fun z hz => (hJ _ u z).mpr ⟨hlu u z hz, hu z hz⟩)
    exact le_antisymm (dep_le _ _ _ _ _) (le_dep H q (J (lu u)) le_rfl hd)
  -- counting, class by class
  have hex : ∀ p : W, ∃ R : Fin m × Fin K × W → Fin (s + 1), ∀ u v, P.r p u → P.r p v →
      s ^ 32 < H.dist u v → (∀ w, H.dist u w ≤ 3 * s ^ 8 → P.r u w) →
      ∃ c, φ (lu u) c u + g R (lu u) c u ≠ φ (lu u) c v + g R (lu u) c v := by
    intro p
    let S : Finset W := Finset.univ.filter fun y => P.r p y
    let Pairs : Finset (W × W) := (S ×ˢ S).filter fun uv =>
      s ^ 32 < H.dist uv.1 uv.2 ∧ ∀ w, H.dist uv.1 w ≤ 3 * s ^ 8 → P.r uv.1 w
    let Fail : W × W → Finset (Fin m × Fin K × W → Fin (s + 1)) := fun uv =>
      Finset.univ.filter fun R => ∀ c, φ (lu uv.1) c uv.1 + g R (lu uv.1) c uv.1 =
        φ (lu uv.1) c uv.2 + g R (lu uv.1) c uv.2
    have hFail : ∀ uv ∈ Pairs, (Fail uv).card * (s + 1) ^ K ≤
        (Finset.univ : Finset (Fin m × Fin K × W → Fin (s + 1))).card := by
      rintro ⟨u, v⟩ huv
      simp only [Pairs, Finset.mem_filter, Finset.mem_product] at huv
      obtain ⟨-, hfar, hu⟩ := huv
      set l := lu u
      set ru := rI l u
      have hdu : dp l u = s + 1 := hdeep u hu
      have hrv : rI l v ≠ ru := fun h => by
        have := hI l u v (hrI' l u v h.symm)
        omega
      let f : (Fin m × Fin K × W → Fin (s + 1)) × (Fin K → Fin (s + 1)) →
          (Fin m × Fin K × W → Fin (s + 1)) :=
        fun Rz i => if i.1 = l ∧ i.2.2 = ru then Rz.2 i.2.1 else Rz.1 i
      have hinj : Set.InjOn f ↑(Fail (u, v) ×ˢ (Finset.univ : Finset (Fin K → Fin (s + 1)))) := by
        rintro ⟨R₁, z₁⟩ h₁ ⟨R₂, z₂⟩ h₂ hf
        simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Fail,
          Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h₁ h₂
        have hz : z₁ = z₂ := funext fun c => by
          have := congrFun hf (l, c, ru)
          simpa [f] using this
        have hoff : ∀ i, ¬ (i.1 = l ∧ i.2.2 = ru) → R₁ i = R₂ i := fun i hi => by
          have := congrFun hf i
          simpa [f, hi] using this
        refine Prod.ext (funext fun i => ?_) hz
        by_cases hi : i.1 = l ∧ i.2.2 = ru
        · obtain ⟨l', c', w'⟩ := i
          obtain ⟨rfl, rfl⟩ := hi
          have e₁ := h₁ c'
          have e₂ := h₂ c'
          have hv : R₁ (lu u, c', rI (lu u) v) = R₂ (lu u, c', rI (lu u) v) :=
            hoff _ (by simp only; exact fun h => hrv h.2)
          have hdu' : dp (lu u) u = s + 1 := hdu
          simp only [g, hdu'] at e₁ e₂
          have b₁ := (R₁ (lu u, c', rI (lu u) u)).isLt
          have b₂ := (R₂ (lu u, c', rI (lu u) u)).isLt
          rw [hv] at e₁
          show R₁ (lu u, c', rI (lu u) u) = R₂ (lu u, c', rI (lu u) u)
          apply Fin.ext
          omega
        · exact hoff i hi
      have hcard := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
      rwa [Finset.card_product, Finset.card_univ (α := Fin K → Fin (s + 1)), Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin] at hcard
    let FF := Pairs.biUnion Fail
    have hFF : FF.card < (Finset.univ : Finset (Fin m × Fin K × W → Fin (s + 1))).card := by
      have hpos : 0 < (Finset.univ : Finset (Fin m × Fin K × W → Fin (s + 1))).card := by
        rw [Finset.card_univ]
        exact Fintype.card_pos
      have hP2 : Pairs.card < (s + 1) ^ K := by
        refine lt_of_le_of_lt ?_ (hsize p)
        refine (Finset.card_filter_le _ _).trans ?_
        have hS : (S : Set W) = {y | P.r p y} := by ext y; simp [S]
        rw [Finset.card_product, sq, ← hS, Set.ncard_coe_finset]
      have h1 : FF.card * (s + 1) ^ K ≤ Pairs.card *
          (Finset.univ : Finset (Fin m × Fin K × W → Fin (s + 1))).card := by
        calc FF.card * (s + 1) ^ K ≤ (∑ uv ∈ Pairs, (Fail uv).card) * (s + 1) ^ K :=
              Nat.mul_le_mul_right _ Finset.card_biUnion_le
          _ = ∑ uv ∈ Pairs, (Fail uv).card * (s + 1) ^ K := Finset.sum_mul _ _ _
          _ ≤ ∑ _uv ∈ Pairs, (Finset.univ : Finset (Fin m × Fin K × W → Fin (s + 1))).card :=
              Finset.sum_le_sum hFail
          _ = _ := by rw [Finset.sum_const, smul_eq_mul]
      by_contra hcon
      push Not at hcon
      have := Nat.mul_le_mul hcon (le_of_lt hP2)
      nlinarith
    obtain ⟨R, -, hR⟩ := Finset.exists_mem_notMem_of_card_lt_card hFF
    refine ⟨R, fun u v hpu hpv hfar hu => ?_⟩
    have hmem : (u, v) ∈ Pairs := by
      simp only [Pairs, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hpu, hpv⟩, hfar, hu⟩
    by_contra hcon
    push Not at hcon
    exact hR (Finset.mem_biUnion.mpr ⟨(u, v), hmem, by simpa [Fail] using hcon⟩)
  choose Rad hRad using hex
  refine ⟨fun l c x => φ l c x + g (Rad (rP x)) l c x, ?_, ?_, ?_, ?_⟩
  · intro l c x y hxy
    by_cases hqxy : q.r x y
    · have h1 : rP x = rP y := hrP x y (Setoid.le_def.mp hqP hqxy)
      simp only
      rw [h1, hgq _ l c x y hqxy]
      have := hE l c x y hxy
      convert this using 2
      ring
    · have h1 := hZ l c x y hxy hqxy
      have h2 := hZ l c y x hxy.symm (fun h => hqxy (q.iseqv.symm h))
      simp only [h1, h2, zero_add]
      by_cases hJxy : (J l).r x y
      · obtain ⟨hIxy, hPxy⟩ := (hJ l x y).mp hJxy
        rw [hrP x y hPxy]
        simp only [g]
        rw [hrI l x y hIxy]
        have a1 := dep_adj H q (J l) (s + 1) hxy
        have a2 := dep_adj H q (J l) (s + 1) hxy.symm
        simp only [dp]
        rw [abs_le]
        constructor <;> omega
      · have a1 := dep_eq_zero H q (J l) (s + 1) hxy hJxy
        have a2 := dep_eq_zero H q (J l) (s + 1) hxy.symm (fun h => hJxy ((J l).iseqv.symm h))
        simp only [g, dp, a1, a2, Nat.zero_sub, Nat.cast_zero, sub_zero, abs_zero, zero_le_one]
  · intro l c x y hxy hPxy
    have h1 := hZ l c x y hxy (fun h => hPxy (Setoid.le_def.mp hqP h))
    have a1 := dep_eq_zero H q (J l) (s + 1) hxy (fun h => hPxy ((hJ l x y).mp h).2)
    simp only [h1, g, dp, a1, Nat.zero_sub, Nat.cast_zero, add_zero]
  · intro x y hxy l c
    have h1 : rP x = rP y := hrP x y (Setoid.le_def.mp hqP hxy)
    simp only
    rw [h1, hgq _ l c x y hxy]
    ring
  · intro u v hfar hPuv hu
    have hpu : P.r (rP u) u := hrP' u
    have hpv : P.r (rP u) v := P.iseqv.trans hpu hPuv
    obtain ⟨c, hc⟩ := hRad (rP u) u v hpu hpv hfar hu
    refine ⟨lu u, c, ?_⟩
    simp only
    rw [← hrP u v hPuv]
    exact hc

/-- B2: one chain of levels, by induction on the number of levels. -/
theorem chain {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (hH : H.Connected)
    (ρ r₀ m : ℕ) (hρ : Growth ρ H)
    (hP : ∀ r : ℕ, r₀ ≤ r → ∀ Q : Fin m → Setoid W, (∀ j u v, (Q j).r u v → H.dist u v ≤ r) →
      ∃ P : Fin m → Setoid W, (∀ j, Q j ≤ P j) ∧
        (∀ j u v, (P j).r u v → H.dist u v ≤ r ^ 4) ∧
        (∀ u, ∃ j, ∀ v, H.dist u v ≤ 3 * r → (P j).r u v))
    (s : ℕ → ℕ) (hs2 : ∀ n, 2 ≤ s n) (hs0 : ∀ n, r₀ ≤ s n)
    (hsucc : ∀ n, s (n + 1) = s n ^ 64) :
    ∀ n, ∃ (P : Fin m → Setoid W) (φ : Fin m → Fin m → Fin (512 * ρ + 1) → W → ℤ),
      (∀ j u v, (P j).r u v → H.dist u v ≤ s n ^ 4) ∧
      (∀ j l c x y, H.Adj x y → |φ j l c x - φ j l c y| ≤ 1) ∧
      (∀ j l c x y, H.Adj x y → ¬ (P j).r x y → φ j l c x = 0) ∧
      (∀ k < n, ∀ u v, s k ^ 32 < H.dist u v → H.dist u v ≤ s (k + 1) →
        ∃ j, (P j).r u v ∧ ∃ l c, φ j l c u ≠ φ j l c v) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => ⊥, fun _ _ _ _ => 0, ?_, ?_, ?_, ?_⟩
    · intro j u v h
      have huv : u = v := by
        have := h
        rwa [show (⊥ : Setoid W).r u v = (u = v) from rfl] at this
      subst huv
      simp
    · intro j l c x y _
      simp
    · intro j l c x y _ _
      rfl
    · intro k hk
      omega
  | succ n ih =>
    obtain ⟨P, φ, hdiam, hE, hZ, hS⟩ := ih
    have hsn := hs2 n
    have h4_64 : s n ^ 4 ≤ s (n + 1) := by
      rw [hsucc]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    have h4_8 : s n ^ 4 ≤ s n ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h8_64 : s n ^ 8 ≤ s (n + 1) := by
      rw [hsucc]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    have h0_8 : r₀ ≤ s n ^ 8 := (hs0 n).trans (Nat.le_self_pow (by norm_num) _)
    obtain ⟨P', hPP', hP'd, hP'pad⟩ :=
      hP (s (n + 1)) (hs0 _) P (fun j u v h => (hdiam j u v h).trans h4_64)
    -- the size of a class of `P' j`
    have hsize : ∀ j x, {y | (P' j).r x y}.ncard ^ 2 < (s n + 1) ^ (512 * ρ + 1) := by
      intro j x
      have hsub : {y | (P' j).r x y} ⊆ {y | H.dist x y ≤ s n ^ 256} := by
        intro y hy
        have := hP'd j x y hy
        rw [hsucc, ← pow_mul] at this
        exact this
      have h256 : 2 ≤ s n ^ 256 := le_trans hsn (Nat.le_self_pow (by norm_num) _)
      have hball := hρ x (s n ^ 256) h256
      have h1 : {y | (P' j).r x y}.ncard ≤ s n ^ (256 * ρ) := by
        rw [pow_mul]
        exact (Set.ncard_le_ncard hsub hball.1).trans hball.2
      calc {y | (P' j).r x y}.ncard ^ 2 ≤ (s n ^ (256 * ρ)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = s n ^ (512 * ρ) := by rw [← pow_mul]; ring_nf
        _ ≤ (s n + 1) ^ (512 * ρ) := Nat.pow_le_pow_left (by omega) _
        _ < (s n + 1) ^ (512 * ρ + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    have hstep : ∀ j, ∃ φ' : Fin m → Fin (512 * ρ + 1) → W → ℤ,
        (∀ l c x y, H.Adj x y → |φ' l c x - φ' l c y| ≤ 1) ∧
        (∀ l c x y, H.Adj x y → ¬ (P' j).r x y → φ' l c x = 0) ∧
        (∀ x y, (P j).r x y → ∀ l c, φ' l c x - φ' l c y = φ j l c x - φ j l c y) ∧
        (∀ u v, s n ^ 32 < H.dist u v → (P' j).r u v →
          (∀ w, H.dist u w ≤ 3 * s n ^ 8 → (P' j).r u w) → ∃ l c, φ' l c u ≠ φ' l c v) := by
      intro j
      obtain ⟨I, hPI, hId, hIpad⟩ :=
        hP (s n ^ 8) h0_8 (fun _ => P j) (fun _ u v h => (hdiam j u v h).trans h4_8)
      exact step H hH m (512 * ρ + 1) (s n) hsn (P j) (P' j) I (hPP' j) hPI (hdiam j)
        (fun l x y h => by have := hId l x y h; rwa [← pow_mul] at this) hIpad (hsize j)
        (φ j) (hE j) (hZ j)
    choose φ' hE' hZ' hpres hnew using hstep
    refine ⟨P', φ', hP'd, hE', hZ', ?_⟩
    intro k hk u v hfar hnear
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · obtain ⟨j, hPuv, l, c, hne⟩ := hS k hk u v hfar hnear
      refine ⟨j, Setoid.le_def.mp (hPP' j) hPuv, l, c, ?_⟩
      intro h
      apply hne
      have := hpres j u v hPuv l c
      linarith
    · obtain ⟨j, hj⟩ := hP'pad u
      have hPuv : (P' j).r u v := hj v (by omega)
      exact ⟨j, hPuv, hnew j u v hfar hPuv (fun w hw => hj w (by omega))⟩

theorem finiteF_of_padded (ρ r₀ m : ℕ)
    (hP : ∀ {W : Type u} [Fintype W] [DecidableEq W] (H : SimpleGraph W), H.Connected → Growth ρ H →
      ∀ r : ℕ, r₀ ≤ r → ∀ Q : Fin m → Setoid W, (∀ j u v, (Q j).r u v → H.dist u v ≤ r) →
      ∃ P : Fin m → Setoid W, (∀ j, Q j ≤ P j) ∧
        (∀ j u v, (P j).r u v → H.dist u v ≤ r ^ 4) ∧
        (∀ u, ∃ j, ∀ v, H.dist u v ≤ 3 * r → (P j).r u v)) :
    ∃ D : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected → Growth ρ H →
      ∃ φ : W → (Fin D → ℤ), Function.Injective φ ∧
        ∀ u v, H.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1 := by
  classical
  set B := max r₀ 2 with hB
  have hB2 : 2 ≤ B := le_max_right _ _
  have hB0 : r₀ ≤ B := le_max_left _ _
  refine ⟨Fintype.card (Fin (B ^ (32 * ρ)) ⊕ (Fin 6 × Fin m × Fin m × Fin (512 * ρ + 1))), ?_⟩
  intro W _ _ H _ hH hρ
  -- B1: short distances, by a greedy colouring
  have hball32 := hρ
  obtain ⟨col, hcol⟩ := greedy_coloring (fun x y : W => x ≠ y ∧ H.dist x y ≤ B ^ 32)
    (B ^ (32 * ρ)) (fun x h => h.1 rfl)
    (fun x y h => ⟨h.1.symm, by rw [SimpleGraph.dist_comm]; exact h.2⟩) (by
      intro x
      have h32 : 2 ≤ B ^ 32 := le_trans hB2 (Nat.le_self_pow (by norm_num) _)
      have hb := hρ x (B ^ 32) h32
      have hlt : {y | x ≠ y ∧ H.dist x y ≤ B ^ 32}.ncard < {w | H.dist x w ≤ B ^ 32}.ncard := by
        refine Set.ncard_lt_ncard ?_ hb.1
        refine ⟨fun y hy => hy.2, fun h => ?_⟩
        have : x ∈ {y | x ≠ y ∧ H.dist x y ≤ B ^ 32} := h (by simp)
        exact this.1 rfl
      rw [pow_mul]
      exact lt_of_lt_of_le hlt hb.2)
  -- B2: the six chains
  let s : Fin 6 → ℕ → ℕ := fun e n => B ^ 2 ^ ((e : ℕ) + 6 * n)
  have hs2 : ∀ e n, 2 ≤ s e n := fun e n =>
    le_trans hB2 (Nat.le_self_pow (by positivity) _)
  have hs0 : ∀ e n, r₀ ≤ s e n := fun e n =>
    le_trans hB0 (Nat.le_self_pow (by positivity) _)
  have hsucc : ∀ e n, s e (n + 1) = s e n ^ 64 := fun e n => by
    simp only [s]
    rw [← pow_mul]
    congr 1
    rw [show (e : ℕ) + 6 * (n + 1) = ((e : ℕ) + 6 * n) + 6 by ring, pow_add]
    norm_num
  let nC : ℕ := (Finset.univ ×ˢ Finset.univ : Finset (W × W)).sup (fun p => H.dist p.1 p.2) + 1
  have hch : ∀ e : Fin 6, ∃ (P : Fin m → Setoid W)
      (φ : Fin m → Fin m → Fin (512 * ρ + 1) → W → ℤ),
      (∀ j u v, (P j).r u v → H.dist u v ≤ s e nC ^ 4) ∧
      (∀ j l c x y, H.Adj x y → |φ j l c x - φ j l c y| ≤ 1) ∧
      (∀ j l c x y, H.Adj x y → ¬ (P j).r x y → φ j l c x = 0) ∧
      (∀ k < nC, ∀ u v, s e k ^ 32 < H.dist u v → H.dist u v ≤ s e (k + 1) →
        ∃ j, (P j).r u v ∧ ∃ l c, φ j l c u ≠ φ j l c v) := fun e =>
    chain H hH ρ r₀ m hρ (fun r hr Q hQ => hP H hH hρ r hr Q hQ) (s e) (hs2 e) (hs0 e)
      (hsucc e) nC
  choose Pc Φ hdiamc hE hZc hS using hch
  -- the map on the index type, then on `Fin D`
  let φ₀ : W → (Fin (B ^ (32 * ρ)) ⊕ (Fin 6 × Fin m × Fin m × Fin (512 * ρ + 1))) → ℤ :=
    fun x => Sum.elim (fun c => if col x = c then 1 else 0)
      (fun t => Φ t.1 t.2.1 t.2.2.1 t.2.2.2 x)
  let eqv := Fintype.equivFin (Fin (B ^ (32 * ρ)) ⊕ (Fin 6 × Fin m × Fin m × Fin (512 * ρ + 1)))
  refine ⟨fun x i => φ₀ x (eqv.symm i), ?_, ?_⟩
  · intro x y hxy
    have h0 : φ₀ x = φ₀ y := funext fun t => by
      have := congrFun hxy (eqv t)
      simpa using this
    by_contra hne
    have hd1 : 0 < H.dist x y := hH.pos_dist_of_ne hne
    by_cases hshort : H.dist x y ≤ B ^ 32
    · have hc := hcol x y ⟨hne, hshort⟩
      have := congrFun h0 (Sum.inl (col x))
      simp only [φ₀, Sum.elim_inl] at this
      rw [if_neg (Ne.symm hc)] at this
      exact one_ne_zero this
    · push Not at hshort
      set d := H.dist x y with hd
      have hex : ∃ i, d ≤ B ^ 2 ^ i := ⟨d, by
        have h1 : d < 2 ^ d := Nat.lt_two_pow_self
        have h2 : 2 ^ d ≤ B ^ d := Nat.pow_le_pow_left hB2 d
        have h3 : B ^ d ≤ B ^ 2 ^ d := Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self).le
        omega⟩
      set i := Nat.find hex with hi
      have hdi : d ≤ B ^ 2 ^ i := Nat.find_spec hex
      have hmin : ∀ i' < i, ¬ d ≤ B ^ 2 ^ i' := fun i' h => Nat.find_min hex h
      have hi6 : 6 ≤ i := by
        by_contra h
        push Not at h
        have : B ^ 2 ^ i ≤ B ^ 32 := Nat.pow_le_pow_right (by omega) (by
          have : 2 ^ i ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
          simpa using this)
        omega
      have hid : i ≤ d := Nat.find_min' hex (by
        have h1 : d < 2 ^ d := Nat.lt_two_pow_self
        have h2 : 2 ^ d ≤ B ^ d := Nat.pow_le_pow_left hB2 d
        have h3 : B ^ d ≤ B ^ 2 ^ d := Nat.pow_le_pow_right (by omega) (Nat.lt_two_pow_self).le
        omega)
      have hdC : d < nC := by
        have : d ≤ (Finset.univ ×ˢ Finset.univ : Finset (W × W)).sup (fun p => H.dist p.1 p.2) :=
          Finset.le_sup (f := fun p : W × W => H.dist p.1 p.2) (by simp : (x, y) ∈ _)
        simp only [nC]
        omega
      let e : Fin 6 := ⟨(i - 6) % 6, Nat.mod_lt _ (by norm_num)⟩
      set k := (i - 6) / 6 with hk
      have hie : i = (e : ℕ) + 6 * k + 6 := by simp only [e]; omega
      have hlow : s e k ^ 32 < d := by
        have := hmin (i - 1) (by omega)
        push Not at this
        simp only [s]
        rw [← pow_mul]
        have : 2 ^ ((e : ℕ) + 6 * k) * 32 = 2 ^ (i - 1) := by
          rw [show i - 1 = ((e : ℕ) + 6 * k) + 5 by omega]
          ring
        rw [this]
        assumption
      have hhigh : d ≤ s e (k + 1) := by
        simp only [s]
        rw [show (e : ℕ) + 6 * (k + 1) = i by omega]
        exact hdi
      obtain ⟨j, -, l, c, hne'⟩ := hS e k (by omega) x y hlow hhigh
      have := congrFun h0 (Sum.inr (e, j, l, c))
      simp only [φ₀, Sum.elim_inr] at this
      exact hne' this
  · intro x y hxy i
    simp only [φ₀]
    rcases eqv.symm i with c | ⟨e, j, l, c⟩
    · simp only [Sum.elim_inl]
      split_ifs <;> norm_num
    · simp only [Sum.elim_inr]
      exact hE e j l c x y hxy

theorem finiteF (ρ : ℕ) : ∃ D : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected → Growth ρ H →
    ∃ φ : W → (Fin D → ℤ), Function.Injective φ ∧
      ∀ u v, H.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1 := by
  obtain ⟨r₀, m, h⟩ := padded_nested.{u} ρ
  exact finiteF_of_padded ρ r₀ m h


lemma growth_rate {V : Type u} {G : SimpleGraph V} (h : PolynomialGrowth G) :
    ∃ ρ, Growth ρ G := by
  obtain ⟨C, k, hC⟩ := h
  refine ⟨Nat.clog 2 C + 2 * k, fun v R hR => ⟨(hC v R).1, (hC v R).2.trans ?_⟩⟩
  rw [pow_add, pow_mul]
  apply Nat.mul_le_mul
  · exact (Nat.le_pow_clog (by decide : 1 < 2) C).trans (Nat.pow_le_pow_left hR _)
  · exact Nat.pow_le_pow_left (by nlinarith) _

lemma scale_embedding {V : Type u} [Infinite V] {G : SimpleGraph V} {D : ℕ} (φ : V → Fin D → ℤ)
    (hi : Function.Injective φ) (he : ∀ u v, G.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1) :
    SeparatedEdgeContraction G := by
  have hD : 0 < D := by
    by_contra! h
    have hz : D = 0 := by omega
    subst D
    obtain ⟨v, w, hvw⟩ := exists_pair_ne V
    exact hvw (hi (funext fun i => Fin.elim0 i))
  let s := Real.sqrt D
  have hs : 0 < s := by unfold s; positivity
  let f : V → EuclideanSpace ℝ (Fin D) := fun v => WithLp.toLp 2 fun i => (φ v i : ℝ) / s
  have hcoord : ∀ v w i, dist (f v i) (f w i) = (↑|φ v i - φ w i| : ℝ) / s := by
    intro v w i
    rw [Real.dist_eq]
    change |(φ v i : ℝ) / s - (φ w i : ℝ) / s| = _
    rw [← sub_div, abs_div, abs_of_pos hs]
    push_cast <;> rfl
  refine ⟨D, f, 1 / (2 * s), by positivity, ?_, ?_⟩
  · intro v w hvw
    obtain ⟨i, hne⟩ := Function.ne_iff.mp (hi.ne hvw)
    have h₁ : 1 ≤ |φ v i - φ w i| := by
      have hp : 0 < |φ v i - φ w i| := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega
    have h₂ : (1 : ℝ) ≤ ↑|φ v i - φ w i| := by exact_mod_cast h₁
    calc
      _ < 1 / s := by
        apply div_lt_div_of_pos_left (by norm_num) hs
        linarith
      _ ≤ dist (f v i) (f w i) := by
        rw [hcoord]
        exact div_le_div_of_nonneg_right h₂ hs.le
      _ ≤ _ := PiLp.dist_apply_le _ _ i
  · intro v w hvw
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
    refine ⟨zero_le_one, ?_⟩
    calc
      _ ≤ ∑ _i : Fin D, (1 / s) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hcoord]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast he v w hvw i) hs.le) 2
      _ = (D : ℝ) * (1 / s) ^ 2 := by simp
      _ = 1 ^ 2 := by
        rw [div_pow, ← mul_div_assoc, show s ^ 2 = (D : ℝ) from Real.sq_sqrt (by positivity)]
        field_simp


theorem assembly (hF : ∀ ρ : ℕ, ∃ D : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj], H.Connected → Growth ρ H →
    ∃ φ : W → (Fin D → ℤ), Function.Injective φ ∧
      ∀ u v, H.Adj u v → ∀ i, |φ u i - φ v i| ≤ 1)
    {V : Type u} (G : SimpleGraph V) (hG : G.Connected) (hV : Infinite V) :
    SeparatedEdgeContraction G ↔ PolynomialGrowth G := by
  refine ⟨growth_of_separatedEdgeContraction G hG, fun h => ?_⟩
  obtain ⟨ρ, hρ⟩ := growth_rate h
  obtain ⟨D, hd⟩ := hF ρ
  obtain ⟨φ, hi, he⟩ := compactness ρ D hd G hG hρ
  exact scale_embedding φ hi he

theorem assembled {V : Type u} (G : SimpleGraph V) (hG : G.Connected) (hV : Infinite V) :
    SeparatedEdgeContraction G ↔ PolynomialGrowth G :=
  assembly finiteF G hG hV

end OMA.S_mo_440451_c2

theorem OMA.solution : type_of% @OMA.S_mo_440451_c2.main := by
  exact fun G hG hV => OMA.S_mo_440451_c2.assembled G hG hV


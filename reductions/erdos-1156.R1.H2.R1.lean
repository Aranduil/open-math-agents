import OMAReductions.R_erdos_1156_R1

/-!
Plant one set at a time. At each stage the exceptional graphs have mass
at most 1/16 by the discrepancy estimate. On the other graphs, as long as
the target saving has yet to be reached, the expected remaining deficit
falls by at least 1/t. Summing up to time h bounds the failure probability
by 1/16 + 2kt/h. Independence is used only to exchange the next seed
with an unused seed. The successive graphs need not be independent.
-/

namespace OMA.R_erdos_1156_R1_H2_R1

open Classical Filter OMA.S_erdos_1156

/-- For most ordinary graphs, a positive fraction of the b-sets are pivotal.
The reciprocal fraction t must allow at least 32 k trials per t steps. -/
def H1 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ b h t : ℕ, b ≤ n ∧ 0 < h ∧ 32 * k * t ≤ h ∧
    let A := ∑ j ∈ Finset.range (b + 1),
      b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    let S := {s : Finset (Fin n) // s.card = b}
    let B := Fintype.card S
    let step (G : SimpleGraph (Fin n)) (s : S) := G.deleteEdges {e | ∀ v ∈ e, v ∈ s.val}
    1024 * h ^ 2 * (A - n.choose b) ≤ n.choose b ∧
    32 * (∑ G : SimpleGraph (Fin n),
      if t * (∑ s : S, if chi (step G s) < chi G then 1 else 0) < B then 1 else 0)
      ≤ Fintype.card (SimpleGraph (Fin n))

/-- One-step discrepancy at the scale of the overlap sum. The test can
depend on the graph in any way, and there is only one random set. -/
def H2 : Prop :=
  ∀ n b h : ℕ, b ≤ n →
    let A := ∑ j ∈ Finset.range (b + 1),
      b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    let S := {s : Finset (Fin n) // s.card = b}
    let step (G : SimpleGraph (Fin n)) (s : S) := G.deleteEdges {e | ∀ v ∈ e, v ∈ s.val}
    1024 * h ^ 2 * (A - n.choose b) ≤ n.choose b →
    ∀ f : SimpleGraph (Fin n) → ℕ, (∀ G, f G ≤ 1) →
      32 * h * (∑ s : S, ∑ G, f (step G s)) ≤
        32 * h * Fintype.card S * (∑ G, f G) +
          Fintype.card S * Fintype.card (SimpleGraph (Fin n))

section
variable {V S : Type} [Fintype V] [Fintype S] {h : ℕ}

/-- Exchange a fresh seed with coordinate i. Earlier states see neither. -/
private lemma resample (i : Fin h) (X : V × (Fin h → S) → V)
    (hx : ∀ v s a, X (v, Function.update s i a) = X (v, s))
    (f : V → V → S → ℕ) :
    Fintype.card S * (∑ z : V × (Fin h → S), f z.1 (X z) (z.2 i)) =
      ∑ a : S, ∑ z : V × (Fin h → S), f z.1 (X z) a := by
  let swap : S × (V × (Fin h → S)) → S × (V × (Fin h → S)) :=
    fun ⟨a, v, s⟩ => (s i, v, Function.update s i a)
  have hinv : Function.Involutive swap := by
    rintro ⟨a,v,s⟩
    simp [swap, Function.update_idem]
  have heq := Fintype.sum_equiv (hinv.toPerm)
    (fun p => f p.2.1 (X p.2) (p.2.2 i)) (fun p => f p.2.1 (X p.2) p.1)
    (by rintro ⟨a,v,s⟩; change f v (X (v,s)) (s i) =
          f v (X (v,Function.update s i a)) (s i); rw [hx])
  simpa only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, smul_eq_mul] using heq

private lemma drift (step : V → S → V) (w : V → ℕ)
    (mono : ∀ v a, w (step v a) ≤ w v)
    (X : ℕ → V × (Fin h → S) → V)
    (init : ∀ z, X 0 z = z.1)
    (next : ∀ i : Fin h, ∀ z, X (i.val + 1) z = step (X i.val z) (z.2 i))
    (past : ∀ i : Fin h, ∀ v s a, X i.val (v, Function.update s i a) = X i.val (v, s))
    (Bpos : 0 < Fintype.card S) (hp : 0 < h) (k t : ℕ) (ht : 32 * k * t ≤ h)
    (disc : ∀ f : V → ℕ, (∀ v, f v ≤ 1) →
      32 * h * (∑ a : S, ∑ v, f (step v a)) ≤
        32 * h * Fintype.card S * (∑ v, f v) + Fintype.card S * Fintype.card V)
    (rare : 32 * (∑ v : V,
      if t * (∑ s : S, if w (step v s) < w v then 1 else 0) < Fintype.card S then 1 else 0)
      ≤ Fintype.card V) :
    8 * (∑ z, if w z.1 < w (X h z) + 2*k then 1 else 0) ≤ Fintype.card (V × (Fin h → S)) := by
  let Ω := V × (Fin h → S)
  let N := Fintype.card Ω
  let B := Fintype.card S
  let T := Fintype.card (Fin h → S)
  have hN : N = Fintype.card V * T := Fintype.card_prod _ _
  let drop (v : V) (s : S) : ℕ := if w (step v s) < w v then 1 else 0
  let bad (v : V) : ℕ := if t * (∑ s, drop v s) < B then 1 else 0
  -- One-step bias accumulates at most linearly along the prefixes.
  have transfer (i : ℕ) (hi : i ≤ h) (f : V → ℕ) (hf : ∀ v, f v ≤ 1) :
      32 * h * (∑ z, f (X i z)) ≤ 32 * h * T * (∑ v, f v) + i * N := by
    induction i generalizing f with
    | zero =>
      simp only [init, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, ← Finset.mul_sum, zero_mul, add_zero, T, mul_assoc]
      exact le_rfl
    | succ i ih =>
      let j : Fin h := ⟨i, hi⟩
      have eq := resample j (X i) (past j) (fun _ v a => f (step v a))
      have eq' : B * (∑ z, f (X (i+1) z)) = ∑ a, ∑ z, f (step (X i z) a) := by
        simp_rw [show ∀ z, X (i+1) z = step (X i z) (z.2 j) from next j]
        exact eq
      have aux := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
        ih (by omega) (fun v => f (step v a)) (fun v => hf _))
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, smul_eq_mul] at aux
      apply Nat.le_of_mul_le_mul_left _ Bpos
      change B * _ ≤ B * _
      rw [mul_left_comm B, eq']
      have aux' := Nat.mul_le_mul_left T (disc f hf)
      rw [hN] at aux ⊢
      unfold B at *
      linarith only [aux, aux']
  have few (i : ℕ) (hi : i ≤ h) : 16 * (∑ z, bad (X i z)) ≤ N := by
    have tr := transfer i hi bad (by intro v; unfold bad; split <;> omega)
    change 32 * (∑ v, bad v) ≤ Fintype.card V at rare
    apply Nat.le_of_mul_le_mul_left _ hp
    have hr := Nat.mul_le_mul_left (h*T) rare
    have hi' := Nat.mul_le_mul_right N hi
    rw [hN] at tr hi' ⊢
    linarith only [tr, hr, hi']
  let need (v u : V) := w u + 2*k - w v
  let active (v u : V) : ℕ := if 0 < need v u then 1 else 0
  let F (i : ℕ) := ∑ z : Ω, active z.1 (X i z)
  let D (i : ℕ) := ∑ z : Ω, need z.1 (X i z)
  have decr (v u : V) (a : S) : need v (step u a) ≤ need v u := by
    unfold need
    have := mono u a
    omega
  have decF (i : Fin h) : F (i.val+1) ≤ F i.val := by
    apply Finset.sum_le_sum
    intro z _
    rw [next i z]
    unfold active
    have := decr z.1 (X i.val z) (z.2 i)
    split_ifs <;> omega
  have point (v u : V) :
      B * active v u + t * (∑ a, need v (step u a)) ≤
        B * bad u + t * (B * need v u) := by
    have weak : (∑ a, need v (step u a)) ≤ B * need v u := by
      simpa [B] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => decr v u a)
    have hweak := Nat.mul_le_mul_left t weak
    unfold active bad
    split
    · rename_i hpos
      split
      · exact Nat.add_le_add_left hweak _
      · rename_i hmany
        have hh (a : S) : drop u a + need v (step u a) ≤ need v u := by
          have := mono u a
          unfold need at *
          unfold drop
          split <;> omega
        have hs := Finset.sum_le_sum (s := Finset.univ) (fun a _ => hh a)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
        have hu := Nat.mul_le_mul_left t hs
        rw [mul_add] at hu
        change _ ≤ t * (B * need v u) at hu
        simp only [mul_one, mul_zero, zero_add]
        omega
    · simp only [mul_zero, zero_add]
      exact hweak.trans (Nat.le_add_left _ _)
  have one (i : Fin h) : F i.val + t * D (i.val+1) ≤
      (∑ z, bad (X i.val z)) + t * D i.val := by
    have hs := Finset.sum_le_sum (s := Finset.univ)
      (fun z _ => point z.1 (X i.val z))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    have eq := resample i (X i.val) (past i) (fun v u a => need v (step u a))
    have he : B * D (i.val+1) = ∑ a, ∑ z, need z.1 (step (X i.val z) a) := by
      unfold D
      simp_rw [next i]
      exact eq
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun z a => need z.1 (step (X i.val z) a)), ← he] at hs
    apply Nat.le_of_mul_le_mul_left _ Bpos
    change B * _ ≤ B * _
    rw [mul_add, mul_add B (∑ z, bad (X i.val z)), mul_left_comm B t, mul_left_comm B t]
    exact hs
  have total (i : ℕ) (hi : i ≤ h) :
      16 * i * F i + 16 * t * D i ≤ i * N + 16 * t * D 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      let j : Fin h := ⟨i, hi⟩
      have hj : F (i+1) ≤ F i := decF j
      have ho : F i + t * D (i+1) ≤ (∑ z, bad (X i z)) + t * D i := one j
      linarith only [ih (by omega), Nat.mul_le_mul_left i hj, hj, ho, few i (by omega)]
  have initD : D 0 = N * (2*k) := by
    simp [D, need, init, N, Ω]
  have last := total h le_rfl
  rw [initD] at last
  have hh := Nat.mul_le_mul_right N ht
  have result : 8 * F h ≤ N := by
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith only [last, hh, Nat.zero_le (16 * t * D h)]
  simpa only [F, active, need, Nat.sub_pos_iff_lt] using result

end

theorem main : H1 → H2 → OMA.R_erdos_1156_R1.H2 := by
  intro h₁ h₂ k
  filter_upwards [h₁ k] with n hn
  obtain ⟨b,h,t,hb,hp,ht,hbudget,hrare⟩ := hn
  refine ⟨b,h,hb,?_⟩
  intro A Seeds Ω plant freq
  constructor
  · change 1024 * h ^ 2 * (A - n.choose b) ≤ n.choose b at hbudget
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 1024))) hbudget
  let S := {s : Finset (Fin n) // s.card = b}
  let step (G : SimpleGraph (Fin n)) (s : S) := G.deleteEdges {e | ∀ v ∈ e, v ∈ s.val}
  let X (i : ℕ) (z : Ω) := z.1.deleteEdges
    {e | ∃ j : Fin h, j.val < i ∧ ∀ v ∈ e, v ∈ (z.2 j).val}
  have mono (G : SimpleGraph (Fin n)) (s : S) : chi (step G s) ≤ chi G := by
    apply ENat.toNat_le_toNat (SimpleGraph.chromaticNumber_mono G (G.deleteEdges_le _))
    exact ne_of_lt (lt_of_le_of_lt SimpleGraph.chromaticNumber_le_card (by simp))
  have init (z : Ω) : X 0 z = z.1 := by
    ext u v
    simp [X]
  have next (i : Fin h) (z : Ω) : X (i.val+1) z = step (X i.val z) (z.2 i) := by
    ext u v
    simp only [X, step, SimpleGraph.deleteEdges_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, he⟩
      exact ⟨⟨hu, fun ⟨j,hj,hc⟩ => he ⟨j, by omega, hc⟩⟩, fun hc => he ⟨i, by omega, hc⟩⟩
    · rintro ⟨⟨hu, he⟩, hi⟩
      refine ⟨hu, ?_⟩
      rintro ⟨j,hj,hc⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hl | hl
      · exact he ⟨j,hl,hc⟩
      · have : j = i := Fin.ext hl
        subst j
        exact hi hc
  have past (i : Fin h) (v : SimpleGraph (Fin n)) (s : Seeds) (a : S) :
      X i.val (v, Function.update s i a) = X i.val (v,s) := by
    unfold X
    congr 1
    ext e
    simp only [Set.mem_ofPred_eq]
    apply exists_congr
    intro j
    by_cases hji : j = i
    · simp [hji]
    · rw [Function.update_of_ne hji]
  have last (z : Ω) : X h z = plant z := by
    simp [X, plant]
  have hs : 0 < Fintype.card S := by
    simpa [S, Fintype.card_finset_len] using Nat.choose_pos hb
  have bound := drift (h := h) step chi mono X init next past hs hp k t ht
    (h₂ n b h hb hbudget) hrare
  have : Nonempty S := Fintype.card_pos_iff.mp hs
  have : Nonempty Seeds := inferInstanceAs (Nonempty (Fin h → S))
  have hΩ : (0 : ℝ) < Fintype.card Ω := by positivity
  let bad (z : Ω) := ¬ ((chi (plant z) : ℝ) + 2 * (k : ℝ) ≤ (chi z.1 : ℝ))
  have heq (z : Ω) : bad z ↔ chi z.1 < chi (X h z) + 2*k := by
    rw [last]
    unfold bad
    rw [not_le]
    norm_cast
  change freq bad ≤ 1 / 8
  unfold freq
  rw [div_le_div_iff₀ hΩ (by norm_num : (0 : ℝ) < 8), one_mul, mul_comm]
  norm_cast
  have ind : (∑ z : Ω, if bad z then (1 : ℕ) else 0) =
      (@Finset.filter Ω bad (fun _ => Classical.propDecidable _) Finset.univ).card := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    apply congrArg Finset.card
    ext z
    simp
  rw [← ind]
  simp_rw [heq]
  exact bound

end OMA.R_erdos_1156_R1_H2_R1

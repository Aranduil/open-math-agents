import OMAStatements.S_mo_132409_c2

namespace OMA.P_mo_132409_c2

open OMA.S_mo_132409_c2

/-- If `H u + m g ≤ w k` is solvable for every `m`, then `H d + g ≤ 0` is solvable. -/
lemma ray {J K V : Type} [Fintype J] [Finite K] [AddCommGroup V] [Module ℝ V] (H : V →ₗ[ℝ] J → ℝ)
    (g : J → ℝ) (w : K → J → ℝ) (hw : ∀ m : ℕ, ∃ k u, H u + (m:ℝ) • g ≤ w k) : ∃ d, H d + g ≤ 0 := by
  classical
  -- a solution with a maximal set of tight constraints
  have key : ∀ m : ℕ, ∃ (k : K) (T : Finset J) (u : V), H u + (m:ℝ) • g ≤ w k ∧
      (∀ j ∈ T, H u j + m * g j = w k j) ∧ ∀ v, (∀ j ∈ T, H v j = 0) → H v ≤ 0 := fun m => by
    obtain ⟨k, u, h⟩ := hw m
    obtain ⟨T, ⟨u, hu, hT⟩, hmax⟩ := Set.Finite.exists_maximal (Set.toFinite
      {T : Finset J | ∃ u, H u + (m:ℝ) • g ≤ w k ∧ ∀ j ∈ T, H u j + m * g j = w k j}) ⟨∅, u, h, by simp⟩
    refine ⟨k, T, u, hu, hT, fun v hv i => le_of_not_gt fun hi => ?_⟩
    obtain ⟨j, hj, hmin⟩ := (Finset.univ.filter fun j => 0 < H v j).exists_min_image
      (fun j => (w k j - (H u j + m * g j)) / H v j) ⟨i, by simpa using hi⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hmin
    set t := (w k j - (H u j + m * g j)) / H v j with ht
    have t0 : 0 ≤ t := div_nonneg (sub_nonneg.2 (hu j)) hj.le
    have := hmax (y := insert j T) ⟨u + t • v, fun l => ?_, fun l hl => ?_⟩ (Finset.subset_insert _ _)
      (Finset.mem_insert_self _ _)
    · exact absurd (hv _ this) hj.ne'
    all_goals simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have : H u l + m * g l ≤ w k l := hu l
      rcases lt_or_ge 0 (H v l) with h | h
      · linarith [(le_div_iff₀ h).1 (hmin l h)]
      · linarith [mul_nonpos_of_nonneg_of_nonpos t0 h]
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · linarith [div_mul_cancel₀ (w k l - (H u l + m * g l)) hj.ne']
      · simp [hv l hl, hT l hl]
  choose k T u hu hT hv using key
  obtain ⟨⟨k₀, T₀⟩, h₀⟩ := Finite.exists_infinite_fiber fun m => (k m, T m)
  rw [Set.infinite_coe_iff] at h₀
  have e : ∀ m, (k m, T m) = (k₀, T₀) → ∀ i ∈ T₀, H (u m) i = w k₀ i - m * g i := fun m hm i hi => by
    cases hm
    linarith [hT m i hi]
  obtain ⟨a, ha : (k a, T a) = (k₀, T₀)⟩ := h₀.nonempty
  obtain ⟨b, hb : (k b, T b) = (k₀, T₀), hab⟩ := h₀.exists_gt a
  have ab : (0:ℝ) < b - a := sub_pos.2 (Nat.cast_lt.2 hab)
  refine ⟨((b:ℝ) - a)⁻¹ • (u b - u a), fun j => le_of_mul_le_mul_left ?_ ab⟩
  simp [mul_add, mul_inv_cancel_left₀ ab.ne']
  by_contra! hX
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) * (w k₀ j - (H (u a) j + a * g j)) /
    (H (u b) j - H (u a) j + (b - a) * g j) + a)
  obtain ⟨c, hc : (k c, T c) = (k₀, T₀), hNc⟩ := h₀.exists_gt N
  have h1 := (div_lt_iff₀ hX).1 (lt_sub_iff_add_lt.2 (hN.trans (Nat.cast_lt.2 hNc)))
  have h2 := hv a (((c:ℝ) - a) • (u b - u a) - ((b:ℝ) - a) • (u c - u a)) (fun i hi => by
    have hi : i ∈ T₀ := (Prod.mk.inj ha).2 ▸ hi
    simp [e a ha i hi, e b hb i hi, e c hc i hi]
    ring) j
  have h3 : H (u c) j + c * g j ≤ w k₀ j := (Prod.mk.inj hc).1 ▸ hu c j
  simp at h2
  linarith [mul_le_mul_of_nonneg_left h3 ab.le]

lemma holds_iff {n : ℕ} (C : MinConstraint n) (x : Fin n → ℝ) :
    C.Holds x ↔ C.const ≤ C.sumA x ∧ C.const ≤ C.sumA x + C.sumB x ∧
      (C.sumA x = C.const ∨ C.sumA x + C.sumB x = C.const) := by
  simp [MinConstraint.Holds, MinConstraint.sumA, MinConstraint.sumB, IsLeast, lowerBounds, or_imp,
    forall_and]
  tauto

/-- For a proper constraint there is a point with prescribed values of the two sums. -/
lemma pts {n : ℕ} (C : MinConstraint n) (hC : ¬ C.Degenerate) : ∃ e f : Fin n → ℝ,
    (∀ s t : ℝ, C.Holds (s • e + t • f) ↔
      C.const ≤ s ∧ C.const ≤ s + t ∧ (s = C.const ∨ s + t = C.const)) ∧
    ∀ s t R : ℝ, |s| ≤ R → |t| ≤ R → ∀ i, |(s • e + t • f) i| ≤ R := by
  unfold MinConstraint.Degenerate at hC
  push Not at hC
  obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ := hC
  have ai := (C.α_mem i).resolve_left hi'
  have bj := (C.β_mem j).resolve_left hj'
  have hjA := Finset.disjoint_right.1 C.disjoint hj
  have hiB := Finset.disjoint_left.1 C.disjoint hi
  refine ⟨Pi.single i 1, Pi.single j 1, fun s t => ?_, fun s t R hs ht k => ?_⟩
  · rw [holds_iff]
    simp [MinConstraint.sumA, MinConstraint.sumB, Pi.single_apply, mul_add, Finset.sum_add_distrib, *]
  · have : i ≠ j := fun h => hjA (h ▸ hi)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp_all
    all_goals linarith [abs_nonneg s]

lemma not_enc {n : ℕ} (C : MinConstraint n) (hC : ¬ C.Degenerate) (q : ℕ) :
    ¬ Encodable q {x | C.Holds x} := by
  rintro ⟨p, r, G, H, L, h, hE⟩
  obtain ⟨e, f, hef, -⟩ := pts C hC
  obtain ⟨d, hd⟩ := ray H.mulVecLin (G.mulVec f)
    (fun z : Fin q → ({0, 1} : Set ℝ) => h - L.mulVec (fun i => z i) - G.mulVec (C.const • e)) fun m => by
    obtain ⟨u, z, hz, H'⟩ :=
      (hE (C.const • e + (m:ℝ) • f)).1 ((hef _ _).2 ⟨le_rfl, by simp, Or.inl rfl⟩)
    refine ⟨fun i => ⟨z i, hz i⟩, u, fun j => ?_⟩
    have := H' j
    simp [Matrix.mulVec_add, Matrix.mulVec_smul] at this ⊢
    linarith
  obtain ⟨u, z, hz, H'⟩ := (hE ((C.const + 1) • e + (-1 : ℝ) • f)).1
    ((hef _ _).2 ⟨by linarith, by linarith, Or.inr (by ring)⟩)
  have h3 : (C.const + 1) • e + (0 : ℝ) • f ∈ {x | C.Holds x} := (hE _).2 ⟨u + d, z, hz, fun j => by
    have a1 := H' j
    have a2 := hd j
    simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg] at a1 a2 ⊢
    linarith⟩
  obtain ⟨-, -, h | h⟩ := (hef _ _).1 h3 <;> linarith

lemma not_enc_box {n : ℕ} (C : MinConstraint n) (hC : ¬ C.Degenerate) (R : ℝ)
    (hR : |C.const| < R) : ¬ Encodable 0 {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
  rintro ⟨p, r, G, H, L, h, hE⟩
  obtain ⟨e, f, hef, hb⟩ := pts C hC
  obtain ⟨ε, hε⟩ : ∃ ε, ε = R - |C.const| := ⟨_, rfl⟩
  have ε0 : 0 < ε := by linarith
  have hcε : |C.const + ε| ≤ R := (abs_add_le _ _).trans (by rw [abs_of_pos ε0]; linarith)
  have εR : |ε| ≤ R := by rw [abs_of_pos ε0]; linarith [abs_nonneg C.const]
  obtain ⟨u1, z1, -, h1⟩ := (hE (C.const • e + ε • f)).1
    ⟨(hef _ _).2 ⟨le_rfl, by linarith, Or.inl rfl⟩, hb _ _ _ hR.le εR⟩
  obtain ⟨u2, z2, -, h2⟩ := (hE ((C.const + ε) • e + (-ε) • f)).1
    ⟨(hef _ _).2 ⟨by linarith, by linarith, Or.inr (by ring)⟩, hb _ _ _ hcε (by rwa [abs_neg])⟩
  have h3 : (C.const + ε / 2) • e + (0 : ℝ) • f ∈ {x | C.Holds x ∧ ∀ i, |x i| ≤ R} :=
    (hE _).2 ⟨(1/2 : ℝ) • (u1 + u2), z1, fun j => j.elim0, fun j => by
      have a1 := h1 j
      have a2 := h2 j
      rw [Subsingleton.elim z2 z1] at a2
      simp [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_neg] at a1 a2 ⊢
      linarith⟩
  obtain ⟨-, -, h | h⟩ := (hef _ _).1 h3.1 <;> linarith

lemma enc_of {n : ℕ} {F : Set (Fin n → ℝ)} {J : Type} [Finite J] (G : J → Fin n → ℝ) (h : J → ℝ)
    (hF : ∀ x, x ∈ F ↔ ∀ j, G j ⬝ᵥ x ≤ h j) : Encodable 0 F := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin J
  refine ⟨0, m, fun j => G (e.symm j), 0, 0, h ∘ e.symm, fun x => ?_⟩
  simp [hF, Matrix.zero_mulVec]
  exact e.forall_congr_left

lemma degen {n : ℕ} (C : MinConstraint n) (hC : C.Degenerate) :
    ∃ (G : Fin 2 → Fin n → ℝ) (h : Fin 2 → ℝ), ∀ x, C.Holds x ↔ ∀ j, G j ⬝ᵥ x ≤ h j := by
  have key : ∀ (S : Finset (Fin n)) (a : Fin n → ℝ), ∃ g, ∀ x : Fin n → ℝ, g ⬝ᵥ x = ∑ i ∈ S, a i * x i :=
    fun S a => ⟨fun i => if i ∈ S then a i else 0, fun x => by
      simp [dotProduct, ite_mul, Finset.sum_ite_mem]⟩
  obtain ⟨gA, dA⟩ : ∃ g, ∀ x, g ⬝ᵥ x = C.sumA x := key C.A C.α
  obtain ⟨gB, dB⟩ : ∃ g, ∀ x, g ⬝ᵥ x = C.sumB x := key C.B C.β
  rcases hC with hC | hC
  · have hA : ∀ x, C.sumA x = 0 := fun x => Finset.sum_eq_zero fun i hi => by simp [hC i hi]
    refine ⟨![-gB, if C.const < 0 then gB else 0],
      ![-C.const, if C.const < 0 then C.const else -C.const], fun x => ?_⟩
    simp [holds_iff, hA, Fin.forall_fin_two]
    split_ifs <;> simp [dB] <;> grind
  · have hB : ∀ x, C.sumB x = 0 := fun x => Finset.sum_eq_zero fun i hi => by simp [hC i hi]
    refine ⟨![-gA, gA], ![-C.const, C.const], fun x => ?_⟩
    simp [holds_iff, hB, Fin.forall_fin_two, dA]
    grind

lemma enc_degen {n : ℕ} (C : MinConstraint n) (hC : C.Degenerate) : Encodable 0 {x | C.Holds x} :=
  let ⟨G, h, H⟩ := degen C hC
  enc_of G h H

lemma enc_degen_box {n : ℕ} (C : MinConstraint n) (hC : C.Degenerate) (R : ℝ) :
    Encodable 0 {x | C.Holds x ∧ ∀ i, |x i| ≤ R} := by
  obtain ⟨G, h, H⟩ := degen C hC
  refine enc_of (Sum.elim G (Sum.elim (fun i => Pi.single i 1) fun i => Pi.single i (-1)))
    (Sum.elim h fun _ => R) fun x => ?_
  simp [H, abs_le', forall_and]

lemma bigM {n : ℕ} (C : MinConstraint n) (R M : ℝ) (hM : |C.const| + n * R ≤ M)
    (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ R) :
    C.sumA x ≤ C.const + M ∧ C.sumA x + C.sumB x ≤ C.const + M := by
  have b : ∀ (T : Finset (Fin n)) (a : Fin n → ℝ), (∀ i, a i = 0 ∨ a i = 1) →
      ∑ i ∈ T, a i * x i ≤ ∑ i ∈ T, |x i| :=
    fun T a ha => Finset.sum_le_sum fun i _ => by rcases ha i with h | h <;> simp [h, le_abs_self]
  have s : ∀ T : Finset (Fin n), ∑ i ∈ T, |x i| ≤ n * R := fun T =>
    (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg _).trans <|
      (Finset.sum_le_sum fun i _ => hx i).trans_eq (by simp)
  have := s (C.A ∪ C.B)
  rw [Finset.sum_union C.disjoint] at this
  unfold MinConstraint.sumA MinConstraint.sumB
  constructor <;> linarith [neg_abs_le C.const, b C.A C.α C.α_mem, b C.B C.β C.β_mem, s C.A]

end OMA.P_mo_132409_c2

open OMA.S_mo_132409_c2 OMA.P_mo_132409_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_132409_c2.main := by
  intro n
  refine ⟨fun C => ⟨⟨fun ⟨q, hq⟩ => by_contra fun hC => not_enc C hC q hq, fun h => ⟨0, enc_degen C h⟩⟩,
    fun hq => by_contra fun hC => not_enc C hC 0 hq, enc_degen C⟩, fun C R hR =>
    ⟨fun hq => by_contra fun hC => not_enc_box C hC R hR hq, fun h => enc_degen_box C h R⟩,
    fun K C R M hM x hx => ⟨fun H => ⟨fun k => if (C k).sumA x = (C k).const then 0 else 1,
      fun k => ite_eq_or_eq _ _ _, fun k => ?_⟩, fun ⟨y, hy, H⟩ k => ?_⟩⟩
  · have := (holds_iff _ _).1 (H k)
    have := bigM (C k) R M (hM k) x hx
    dsimp only
    split_ifs <;> simp <;> grind
  · obtain ⟨h1, h2, h3, h4⟩ := H k
    exact (holds_iff _ _).2 ⟨h1, h2, (hy k).imp (fun h => by simp [h] at h3; linarith)
      fun h => by simp [h] at h4; linarith⟩

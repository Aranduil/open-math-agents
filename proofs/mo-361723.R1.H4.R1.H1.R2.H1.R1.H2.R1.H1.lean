import OMAReductions.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- One-layer cellular approximation: push the disc off an interior point of each cell (smooth approximation and
-- Hausdorff dimension), then project radially to the boundary sphere and along the attaching map.
open Finset Sum Function
namespace OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H1
abbrev DS {a : ℕ} (E : Finset (Fin a)) : Set (Fin a → ℝ) := {x : Fin a → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E}
abbrev RS {m : ℕ} (S : Finset (Finset (Fin m))) : Set (Fin m → ℝ) := {x : Fin m → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ σ ∈ S, ∀ u, 0 < x u → u ∈ σ}
abbrev BS (j : ℕ) : Set (Option (Fin (j + 1)) → ℝ) := {x : Option (Fin (j + 1)) → ℝ | x ∈ stdSimplex ℝ _ ∧ ∃ a, x a = 0}

theorem push {a j : ℕ} (E : Finset (Fin a)) (hE : E.Nonempty) (hc : E.card ≤ j + 1)
    (φ : C((DS E), Fin (j + 1) → ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : C((DS E), Fin (j + 1) → ℝ),
      (∀ z, g z ≠ 0) ∧ ∀ z, ‖g z - φ z‖ < ε := by
  have hoff : ∀ x : (DS E), ∀ u, u ∉ E → x.1 u = 0 := fun x u hu =>
    le_antisymm (not_lt.mp fun h => hu (x.2.2 u h)) (x.2.1.1 u)
  have hcl : IsClosed (DS E) := by
    have : (DS E) = stdSimplex ℝ (Fin a) ∩ ⋂ u, {x | 0 < x u → u ∈ E} := by ext x; simp [DS]
    rw [this]
    refine (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun u => ?_)
    by_cases hu : u ∈ E
    · simp [hu]
    · simp only [hu, imp_false, not_lt]; exact isClosed_le (continuous_apply u) continuous_const
  have : CompactSpace (DS E) := isCompact_iff_compactSpace.mp ((isCompact_stdSimplex ℝ (Fin a)).of_isClosed_subset hcl fun x hx => hx.1)
  obtain ⟨e, he⟩ := hE
  let T := ↥(E.erase e) → ℝ
  let res : (DS E) → T := fun x u => x.1 u.1
  have hres : Continuous res := continuous_pi fun u => (continuous_apply u.1).comp continuous_subtype_val
  have hinj : Injective res := by
    intro x y hxy
    have h1 : ∀ u, u ≠ e → x.1 u = y.1 u := by
      intro u hu
      by_cases h : u ∈ E
      · exact congrFun hxy ⟨u, Finset.mem_erase.mpr ⟨hu, h⟩⟩
      · rw [hoff x u h, hoff y u h]
    apply Subtype.ext
    funext u
    by_cases hu : u = e
    · subst hu
      have h2 := x.2.1.2
      have h3 := y.2.1.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at h2 h3
      have h4 : ∑ v ∈ univ.erase u, x.1 v = ∑ v ∈ univ.erase u, y.1 v :=
        Finset.sum_congr rfl fun v hv => h1 v (Finset.ne_of_mem_erase hv)
      linarith
    · exact h1 u hu
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' (hres.isClosedEmbedding hinj) φ
  obtain ⟨s, hs, hsd, -⟩ := g.continuous.exists_contDiff_approx 1 (ε := fun _ => ε / 2) continuous_const fun _ => by positivity
  have hdim : Module.finrank ℝ T < Module.finrank ℝ (Fin (j + 1) → ℝ) := by
    have h1 := Finset.card_erase_of_mem he
    have h2 : 0 < E.card := Finset.card_pos.mpr ⟨e, he⟩
    simp only [T, Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin]
    omega
  have hden := ContDiff.dense_compl_range_of_finrank_lt_finrank (by exact_mod_cast hs) hdim
  obtain ⟨p, hp, hpr⟩ := hden.exists_dist_lt (0 : Fin (j + 1) → ℝ) (half_pos hε)
  rw [dist_zero_left] at hpr
  refine ⟨⟨fun z => s (res z) - p, (hs.continuous.comp hres).sub continuous_const⟩, fun z hz => hp ⟨res z, sub_eq_zero.mp hz⟩, fun z => ?_⟩
  have h1 : φ z = g (res z) := (congrFun hg z).symm
  have h2 := hsd (res z)
  rw [dist_eq_norm] at h2
  change ‖s (res z) - p - φ z‖ < ε
  calc ‖s (res z) - p - φ z‖ = ‖(s (res z) - g (res z)) - p‖ := by rw [h1]; congr 1; abel
    _ ≤ ‖s (res z) - g (res z)‖ + ‖p‖ := norm_sub_le _ _
    _ < ε := by linarith

def LL {j : ℕ} (w : Fin (j + 1) → ℝ) : Option (Fin (j + 1)) → ℝ := fun a => a.elim (- ∑ k, w k) w

theorem LL_sum {j : ℕ} (w : Fin (j + 1) → ℝ) : ∑ a, LL w a = 0 := by
  rw [Fintype.sum_option]; simp [LL]

theorem LL_cont {j : ℕ} (a : Option (Fin (j + 1))) : Continuous fun w : Fin (j + 1) → ℝ => LL w a := by
  cases a with
  | none => exact (continuous_finsetSum _ fun k _ => continuous_apply k).neg
  | some k => exact continuous_apply k

noncomputable def mu {j : ℕ} (w : Fin (j + 1) → ℝ) : ℝ := univ.sup' univ_nonempty fun a => - LL w a

theorem mu_cont {j : ℕ} : Continuous (mu (j := j)) :=
  Continuous.finset_sup'_apply univ_nonempty fun a _ => (LL_cont a).neg

theorem mu_pos {j : ℕ} {w : Fin (j + 1) → ℝ} (hw : w ≠ 0) : 0 < mu w := by
  by_contra hn
  apply hw
  have h1 : ∀ a, 0 ≤ LL w a := fun a => by
    have := Finset.le_sup' (fun a => - LL w a) (Finset.mem_univ a)
    change _ ≤ mu w at this
    linarith
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => h1 a).mp (LL_sum w)
  funext k
  exact h2 (some k) (Finset.mem_univ _)

noncomputable def rad {j : ℕ} (w : Fin (j + 1) → ℝ) : Option (Fin (j + 1)) → ℝ :=
  fun a => (1 / ((j : ℝ) + 2)) * (1 + LL w a / mu w)

theorem rad_mem {j : ℕ} {w : Fin (j + 1) → ℝ} (hw : w ≠ 0) :
    rad w ∈ (BS j) := by
  have hm := mu_pos hw
  have hj : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  refine ⟨⟨fun a => mul_nonneg (by positivity) ?_, ?_⟩, ?_⟩
  · have := Finset.le_sup' (fun a => - LL w a) (Finset.mem_univ a)
    change _ ≤ mu w at this
    have h2 : -1 ≤ LL w a / mu w := by rw [le_div_iff₀ hm]; linarith
    linarith
  · simp only [rad]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div, LL_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' univ_nonempty fun a => - LL w a
    refine ⟨a, ?_⟩
    have : LL w a = - mu w := by change _ = - (univ.sup' _ _); rw [ha]; ring
    simp only [rad, this]
    rw [neg_div, div_self hm.ne']; ring

theorem rad_eq {j : ℕ} {w : Fin (j + 1) → ℝ} {h : Option (Fin (j + 1)) → ℝ}
    (hh : h ∈ (BS j))
    (hw : ∀ a, LL w a = h a - 1 / ((j : ℝ) + 2)) : rad w = h := by
  have hj : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  obtain ⟨⟨h0, -⟩, a, ha⟩ := hh
  have hm : mu w = 1 / ((j : ℝ) + 2) := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ => ?_
      have := h0 b
      rw [hw]; linarith
    · have := Finset.le_sup' (fun a => - LL w a) (Finset.mem_univ a)
      simp only [hw a, ha] at this
      refine le_trans (by linarith) this
  funext b
  simp only [rad, hm, hw]
  field_simp
  ring

theorem R_compact {m : ℕ} (S : Finset (Finset (Fin m))) :
    IsCompact (RS S) := by
  have : RS S =
      stdSimplex ℝ (Fin m) ∩ ⋃ σ ∈ S, ⋂ u, {x | 0 < x u → u ∈ σ} := by
    ext x; simp [RS]
  rw [this]
  refine (isCompact_stdSimplex ℝ _).inter_right (Set.Finite.isClosed_biUnion S.finite_toSet fun σ _ => isClosed_iInter fun u => ?_)
  by_cases hu : u ∈ σ
  · simp [hu]
  · simp only [hu, imp_false, not_lt]; exact isClosed_le (continuous_apply u) continuous_const

theorem cell {D : Type} [TopologicalSpace D] [CompactSpace D] {j m : ℕ}
    (hpush : ∀ (φ : C(D, Fin (j + 1) → ℝ)) (ε : ℝ), 0 < ε → ∃ g : C(D, Fin (j + 1) → ℝ), (∀ z, g z ≠ 0) ∧ ∀ z, ‖g z - φ z‖ < ε)
    (S : Finset (Finset (Fin m))) (ψ : Fin m → Option (Fin (j + 1)) → ℝ)
    (hΨ : C((RS S),
      (BS j)))
    (hl : ∀ x a, (hΨ x).1 a = ∑ u, x.1 u * ψ u a) (hb : Bijective hΨ)
    (y : D → Fin m → ℝ) (c : D → ℝ) (hy : Continuous y) (hc : Continuous c)
    (hy0 : ∀ z u, 0 ≤ y z u) (hc0 : ∀ z, 0 ≤ c z) (h1 : ∀ z, c z = 0 ∨ ∑ u, y z u + c z = 1)
    (h2 : ∀ z, ∑ u, y z u + c z = 1 → ∃ σ ∈ S, ∀ u, 0 < y z u → u ∈ σ) :
    ∃ N : D → Fin m → ℝ, Continuous N ∧ (∀ z, c z = 0 → N z = y z) ∧
      ∀ z, c z ≠ 0 → N z ∈ (RS S) := by
  have : CompactSpace (RS S) := isCompact_iff_compactSpace.mp (R_compact S)
  let H : (RS S) ≃ₜ (BS j) := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective hΨ hb) hΨ.continuous
  let C : Set D := {z | ∑ u, y z u + c z = 1}
  have hyu : ∀ u, Continuous fun z => y z u := fun u => (continuous_apply u).comp hy
  have hCc : IsClosed C := isClosed_eq ((continuous_finsetSum _ fun u _ => hyu u).add hc) continuous_const
  let φ : C(D, Fin (j + 1) → ℝ) := ⟨fun z k => ∑ u, y z u * (ψ u (some k) - 1 / ((j : ℝ) + 2)),
    continuous_pi fun k => continuous_finsetSum _ fun u _ => (hyu u).mul continuous_const⟩
  have key : ∀ z ∈ C, c z < 1 → ∃ x : (RS S), (∀ u, y z u = (1 - c z) * x.1 u) ∧
      ∀ a, LL (φ z) a = (1 - c z) * ((hΨ x).1 a - 1 / ((j : ℝ) + 2)) := by
    intro z hz hlt
    have hpos : 0 < 1 - c z := by linarith
    have hs : ∑ u, y z u = 1 - c z := by have : ∑ u, y z u + c z = 1 := hz; linarith
    obtain ⟨σ, hσ, hsu⟩ := h2 z hz
    let x : (RS S) := ⟨fun u => y z u / (1 - c z), ⟨⟨fun u => div_nonneg (hy0 z u) hpos.le,
      by rw [← Finset.sum_div, hs, div_self hpos.ne']⟩, σ, hσ, fun u hu => hsu u (by
        by_contra hn
        have h0 : y z u = 0 := le_antisymm (not_lt.mp hn) (hy0 z u)
        simp only [h0, zero_div, lt_irrefl] at hu)⟩⟩
    have hx : ∀ u, y z u = (1 - c z) * x.1 u := fun u => by
      change _ = (1 - c z) * (y z u / (1 - c z)); field_simp
    have hk : ∀ k, φ z k = (1 - c z) * ((hΨ x).1 (some k) - 1 / ((j : ℝ) + 2)) := by
      intro k
      change ∑ u, y z u * (ψ u (some k) - 1 / ((j : ℝ) + 2)) = _
      rw [hl, mul_sub, Finset.mul_sum]
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, hs]
      congr 1
      exact Finset.sum_congr rfl fun u _ => by rw [hx u]; ring
    refine ⟨x, hx, fun a => ?_⟩
    cases a with
    | some k => exact hk k
    | none =>
      change - ∑ k, φ z k = _
      have h3 := (hΨ x).2.1.2
      rw [Fintype.sum_option] at h3
      rw [Finset.sum_congr rfl fun k _ => hk k, ← Finset.mul_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h4 : ∑ k, (hΨ x).1 (some k) = 1 - (hΨ x).1 none := by linarith
      rw [h4]
      have hj : (j : ℝ) + 2 ≠ 0 := by positivity
      push_cast
      field_simp
      ring
  have hne : ∀ z ∈ C, c z < 1 → φ z ≠ 0 := by
    intro z hz hlt h0
    obtain ⟨x, -, hx⟩ := key z hz hlt
    obtain ⟨a, ha⟩ := (hΨ x).2.2
    have h3 := hx a
    have h4 : LL (φ z) a = 0 := by rw [h0]; cases a <;> simp [LL]
    rw [h4, ha] at h3
    have hj : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
    have : 0 < (1 - c z) * (1 / ((j : ℝ) + 2)) := mul_pos (by linarith) hj
    linarith
  obtain ⟨δ, hδ, hδm⟩ := ((hCc.inter (isClosed_le hc (continuous_const (y := (1 : ℝ) / 2)))).isCompact).exists_forall_le'
    (f := fun z => ‖φ z‖) (a := 0) φ.continuous.norm.continuousOn
    fun z hz => norm_pos_iff.mpr (hne z hz.1 (by have : c z ≤ 1 / 2 := hz.2; linarith))
  obtain ⟨g, hg0, hgd⟩ := hpush φ δ hδ
  let κ : D → ℝ := fun z => min 1 (2 * c z)
  have hκ : Continuous κ := continuous_const.min (continuous_const.mul hc)
  let d : D → Fin (j + 1) → ℝ := fun z => φ z + κ z • (g z - φ z)
  have hd : Continuous d := φ.continuous.add (hκ.smul (g.continuous.sub φ.continuous))
  have hdn : ∀ z ∈ C, d z ≠ 0 := by
    intro z hz h0
    rcases le_total (c z) (1 / 2) with h | h
    · have h3 := hδm z ⟨hz, h⟩
      have h4 : φ z = - (κ z • (g z - φ z)) := eq_neg_of_add_eq_zero_left h0
      have h5 : ‖φ z‖ ≤ ‖g z - φ z‖ := by
        rw [h4, norm_neg, norm_smul]
        have h6 : 0 ≤ κ z := le_min zero_le_one (by have := hc0 z; linarith)
        have h7 : ‖κ z‖ ≤ 1 := by rw [Real.norm_of_nonneg h6]; exact min_le_left _ _
        have h8 := mul_le_mul_of_nonneg_right h7 (norm_nonneg (g z - φ z))
        rw [one_mul] at h8
        rw [← h4]
        exact h8
      have := hgd z
      linarith
    · have h3 : κ z = 1 := min_eq_left (by linarith)
      apply hg0 z
      have : d z = g z := by change φ z + κ z • (g z - φ z) = _; rw [h3, one_smul]; abel
      rw [← this, h0]
  let q : ↥C → (BS j) := fun z => ⟨rad (d z.1), rad_mem (hdn z.1 z.2)⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi fun a => continuous_const.mul (continuous_const.add ?_)) _
    exact Continuous.div ((LL_cont a).comp (hd.comp continuous_subtype_val)) (mu_cont.comp (hd.comp continuous_subtype_val))
      fun z => (mu_pos (hdn z.1 z.2)).ne'
  let N : D → Fin m → ℝ := fun z => if h : z ∈ C then (H.symm (q ⟨z, h⟩)).1 else y z
  have hNC : ContinuousOn N C := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Set.domRestrict C N = fun z => (H.symm (q z)).1 := by
      funext z; exact dif_pos z.2
    rw [this]
    exact continuous_subtype_val.comp (H.symm.continuous.comp hq)
  have hN0 : ∀ z, c z = 0 → N z = y z := by
    intro z hz
    by_cases h : z ∈ C
    · change dite _ _ _ = _
      rw [dif_pos h]
      obtain ⟨x, hx, hx2⟩ := key z h (by rw [hz]; exact zero_lt_one)
      have h3 : q ⟨z, h⟩ = hΨ x := by
        apply Subtype.ext
        change rad (d z) = _
        have h4 : d z = φ z := by
          change φ z + κ z • (g z - φ z) = _
          have : κ z = 0 := by simp [κ, hz]
          rw [this, zero_smul, add_zero]
        rw [h4]
        exact rad_eq (hΨ x).2 fun a => by rw [hx2 a, hz]; ring
      have h5 : H.symm (q ⟨z, h⟩) = x := by rw [h3]; exact H.symm_apply_apply x
      rw [h5]
      funext u
      rw [hx u, hz]; ring
    · exact dif_neg h
  refine ⟨N, ?_, hN0, ?_⟩
  · rw [← continuousOn_univ]
    have : (Set.univ : Set D) = {z | c z = 0} ∪ C := by
      ext z; exact ⟨fun _ => h1 z, fun _ => trivial⟩
    rw [this]
    exact (hy.continuousOn.congr fun z hz => hN0 z hz).union_of_isClosed hNC (isClosed_eq hc continuous_const) hCc
  · intro z hz
    have h : z ∈ C := (h1 z).resolve_left hz
    have : N z = (H.symm (q ⟨z, h⟩)).1 := dif_pos h
    rw [this]
    exact (H.symm (q ⟨z, h⟩)).2

theorem tri {a r m : ℕ} (X : Finset (Finset (Fin a))) (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → Fin a)
    (y : Fin a ⊕ Fin r × Option (Fin m) → ℝ) (h0 : ∀ v, 0 ≤ y v) (s : Finset (Fin a ⊕ Fin r × Option (Fin m)))
    (hy : ∀ v, 0 < y v → v ∈ s)
    (hs : (∃ τ ∈ X, τ.image inl = s) ∨ ∃ i, ∃ σ ∈ S i, 
        s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
        ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i)) :
    (∃ τ ∈ X, (∀ v, 0 < y (inl v) → v ∈ τ) ∧ ∀ p, y (inr p) = 0) ∨
    ∃ i, ∃ σ ∈ S i, (∀ p, p.1 ≠ i → y (inr p) = 0) ∧ (∀ u, 0 < y (inr (i, some u)) → u ∈ σ) ∧
      ((∀ v, y (inl v) = 0) ∨ (y (inr (i, none)) = 0 ∧ ∀ v, 0 < y (inl v) → v ∈ σ.image (f i))) := by
  have hz : ∀ v, v ∉ s → y v = 0 := fun v hv => le_antisymm (not_lt.mp fun h => hv (hy v h)) (h0 v)
  rcases hs with ⟨τ, hτ, rfl⟩ | ⟨i, σ, hσ, h | ⟨t, h⟩⟩
  · refine Or.inl ⟨τ, hτ, fun v hv => by simpa using hy _ hv, fun p => hz _ (by simp)⟩
  · refine Or.inr ⟨i, σ, hσ, fun p hp => hz _ fun hn => ?_, fun u hu => ?_, Or.inl fun v => hz _ fun hn => ?_⟩
    · have := h hn
      simp only [mem_insert, mem_image, inr.injEq] at this
      rcases this with h1 | ⟨u, -, h1⟩
      · exact hp (by rw [h1])
      · exact hp (by rw [← h1])
    · simpa using h (hy _ hu)
    · simpa using h hn
  · refine Or.inr ⟨i, σ, hσ, fun p hp => hz _ fun hn => ?_, fun u hu => ?_, Or.inr ⟨hz _ fun hn => ?_, fun v hv => ?_⟩⟩
    · have := h hn
      simp only [mem_union, mem_image, inr.injEq, Function.comp, reduceCtorEq, and_false, exists_false, or_false] at this
      obtain ⟨u, -, h1⟩ := this
      exact hp (by rw [← h1])
    · have := h (hy _ hu)
      simp at this
      exact this.1
    · simpa using h hn
    · have := h (hy _ hv)
      simp only [mem_union, mem_image, mem_filter, reduceCtorEq, and_false, exists_false, false_or, Function.comp, inl.injEq] at this
      obtain ⟨u, ⟨hu, -⟩, h1⟩ := this
      exact mem_image.mpr ⟨u, hu, h1⟩

theorem fsum {a m : ℕ} (f : Fin m → Fin a) (x : Fin m → ℝ) : ∑ v, ∑ u, (if f u = v then x u else 0) = ∑ u, x u := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => by simp

theorem h1 (j a r m : ℕ) (X : Finset (Finset (Fin a))) (S : Fin r → Finset (Finset (Fin m))) (f : Fin r → Fin m → Fin a) (E : Finset (Fin a))
    (hSX : ∀ i, ∀ σ ∈ S i, σ.image (f i) ∈ X)
    (ψ : Fin r → Fin m → Option (Fin (j + 1)) → ℝ) (hΨ : ∀ i, C(RS (S i), BS j))
    (hl : ∀ i x a, (hΨ i x).1 a = ∑ u, x.1 u * ψ i u a) (hb : ∀ i, Bijective (hΨ i)) (hE : E.card ≤ j + 1)
    (Q : Finset (Fin a ⊕ Fin r × Option (Fin m)) → Prop)
    (hQ : ∀ s, Q s → (∃ τ ∈ X, τ.image inl = s) ∨ ∃ i, ∃ σ ∈ S i, 
        s ⊆ insert (inr (i, none)) (σ.image fun u => inr (i, some u)) ∨
        ∃ t, s ⊆ (σ.filter (· ≤ t)).image (fun u => inr (i, some u)) ∪ (σ.filter (t ≤ ·)).image (inl ∘ f i))
    (G : DS E → Fin a ⊕ Fin r × Option (Fin m) → ℝ) (hG : Continuous G)
    (hGs : ∀ x, G x ∈ stdSimplex ℝ _ ∧ ∃ s, Q s ∧ ∀ v, 0 < G x v → v ∈ s)
    (hGb : ∀ x, (∃ u ∈ E, x.1 u = 0) → G x = Sum.elim x.1 fun _ => 0) :
    ∃ F : C(DS E, RS X), ∀ x, (∃ u ∈ E, x.1 u = 0) → (F x).1 = x.1 := by
  rcases E.eq_empty_or_nonempty with rfl | hEn
  · have he : IsEmpty (DS (∅ : Finset (Fin a))) := ⟨fun x => by
      have h1 : ∀ u, x.1 u = 0 := fun u => le_antisymm (not_lt.mp fun h => absurd (x.2.2 u h) (Finset.notMem_empty u)) (x.2.1.1 u)
      have h2 := x.2.1.2
      simp [h1] at h2⟩
    exact ⟨⟨fun x => he.elim x, continuous_of_const fun x => he.elim x⟩, fun x => he.elim x⟩
  have hDc : CompactSpace (DS E) := isCompact_iff_compactSpace.mp (by
    have : DS E = RS {E} := by ext x; simp [DS, RS]
    rw [this]; exact R_compact _)
  have hGv : ∀ v, Continuous fun z => G z v := fun v => (continuous_apply v).comp hG
  have T : ∀ z, (∃ τ ∈ X, (∀ v, 0 < G z (inl v) → v ∈ τ) ∧ ∀ p, G z (inr p) = 0) ∨
      ∃ i, ∃ σ ∈ S i, (∀ p, p.1 ≠ i → G z (inr p) = 0) ∧ (∀ u, 0 < G z (inr (i, some u)) → u ∈ σ) ∧
        ((∀ v, G z (inl v) = 0) ∨ (G z (inr (i, none)) = 0 ∧ ∀ v, 0 < G z (inl v) → v ∈ σ.image (f i))) := fun z => by
    obtain ⟨h, s, hs, hv⟩ := hGs z
    exact tri X S f (G z) h.1 s hv (hQ s hs)
  have hsum : ∀ z, ∑ v, G z (inl v) + ∑ i, (∑ u, G z (inr (i, some u)) + G z (inr (i, none))) = 1 := by
    intro z
    have h := (hGs z).1.2
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
    rw [← h]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Fintype.sum_option, add_comm]
  have hone : ∀ z i, (∀ p : Fin r × Option (Fin m), p.1 ≠ i → G z (inr p) = 0) →
      ∑ v, G z (inl v) + (∑ u, G z (inr (i, some u)) + G z (inr (i, none))) = 1 := by
    intro z i hi
    rw [← hsum z]
    congr 1
    symm
    refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun h => absurd (Finset.mem_univ i) h)
    rw [hi (i', none) hne, Finset.sum_eq_zero fun u _ => hi (i', some u) hne, add_zero]
  have hcell : ∀ i, ∃ N : DS E → Fin m → ℝ, Continuous N ∧ (∀ z, G z (inr (i, none)) = 0 → N z = fun u => G z (inr (i, some u))) ∧
      ∀ z, G z (inr (i, none)) ≠ 0 → N z ∈ RS (S i) := by
    intro i
    refine cell (fun φ ε hε => push E hEn hE φ ε hε) (S i) (ψ i) (hΨ i) (hl i) (hb i)
      (fun z u => G z (inr (i, some u))) (fun z => G z (inr (i, none))) (continuous_pi fun u => hGv _) (hGv _)
      (fun z u => (hGs z).1.1 _) (fun z => (hGs z).1.1 _) (fun z => ?_) (fun z hz => ?_)
    · rcases T z with ⟨τ, -, -, h⟩ | ⟨i', σ, hσ, h1, h2, h3⟩
      · exact Or.inl (h _)
      · by_cases hi : i = i'
        · subst hi
          rcases h3 with h3 | h3
          · right
            have := hone z i h1
            simpa [h3] using this
          · exact Or.inl h3.1
        · exact Or.inl (h1 _ hi)
    · rcases T z with ⟨τ, -, -, h⟩ | ⟨i', σ, hσ, h1, h2, h3⟩
      · simp [h] at hz
      · by_cases hi : i = i'
        · subst hi; exact ⟨σ, hσ, h2⟩
        · have h4 : ∀ o, G z (inr (i, o)) = 0 := fun o => h1 _ hi
          simp [h4] at hz
  choose N hNc hN0 hN1 using hcell
  let F : DS E → Fin a → ℝ := fun z v => G z (inl v) + ∑ i, ∑ u, if f i u = v then N i z u else 0
  have hFc : Continuous F := by
    refine continuous_pi fun v => (hGv _).add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun u _ => ?_)
    split_ifs
    · exact (continuous_apply u).comp (hNc i)
    · exact continuous_const
  have hFX : ∀ z, (∀ p, G z (inr p) = 0) → F z = fun v => G z (inl v) := by
    intro z hz
    funext v
    have : ∀ i u, N i z u = 0 := fun i u => by rw [hN0 i z (hz _)]; exact hz _
    simp [F, this]
  have hFi : ∀ z i, (∀ p : Fin r × Option (Fin m), p.1 ≠ i → G z (inr p) = 0) →
      F z = fun v => G z (inl v) + ∑ u, if f i u = v then N i z u else 0 := by
    intro z i hi
    funext v
    change _ + _ = _
    congr 1
    refine Finset.sum_eq_single i (fun i' _ hne => ?_) (fun h => absurd (Finset.mem_univ i) h)
    refine Finset.sum_eq_zero fun u _ => ?_
    have : N i' z u = 0 := by rw [hN0 i' z (hi (i', none) hne)]; exact hi (i', some u) hne
    rw [this, ite_self]
  have himg : ∀ (i : Fin r) (x : Fin m → ℝ) (σ : Finset (Fin m)), (∀ u, 0 ≤ x u) → (∀ u, 0 < x u → u ∈ σ) →
      ∀ v, 0 < (∑ u, if f i u = v then x u else 0) → v ∈ σ.image (f i) := by
    intro i x σ h0 hx v hv
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv.ne'
    by_cases h : f i u = v
    · rw [if_pos h] at hu
      exact Finset.mem_image.mpr ⟨u, hx u (lt_of_le_of_ne (h0 u) hu.symm), h⟩
    · exact absurd (if_neg h) hu
  have hF : ∀ z, F z ∈ RS X := by
    intro z
    have hG0 := (hGs z).1.1
    rcases T z with ⟨τ, hτ, h2, h⟩ | ⟨i, σ, hσ, h1, h2, h3⟩
    · rw [hFX z h]
      refine ⟨⟨fun v => hG0 _, ?_⟩, τ, hτ, h2⟩
      have := hsum z
      simpa [h] using this
    · have h4 := hone z i h1
      rw [hFi z i h1]
      by_cases hc : G z (inr (i, none)) = 0
      · rw [hN0 i z hc]
        have h5 : ∀ v, 0 < G z (inl v) → v ∈ σ.image (f i) := by
          rcases h3 with h3 | h3
          · intro v hv; rw [h3 v] at hv; exact absurd hv (lt_irrefl _)
          · exact h3.2
        have h6 : ∀ v, 0 ≤ ∑ u, if f i u = v then G z (inr (i, some u)) else 0 := fun v =>
          Finset.sum_nonneg fun u _ => by split_ifs; exacts [hG0 _, le_rfl]
        refine ⟨⟨fun v => add_nonneg (hG0 _) (h6 v), ?_⟩, σ.image (f i), hSX i σ hσ, fun v hv => ?_⟩
        · rw [Finset.sum_add_distrib, fsum (f i) fun u => G z (inr (i, some u))]
          rw [hc, add_zero] at h4; exact h4
        · by_cases h7 : 0 < G z (inl v)
          · exact h5 v h7
          · have h8 : G z (inl v) = 0 := le_antisymm (not_lt.mp h7) (hG0 _)
            simp only [h8, zero_add] at hv
            exact himg i _ σ (fun u => hG0 _) h2 v hv
      · have h5 : ∀ v, G z (inl v) = 0 := by
          rcases h3 with h3 | h3
          · exact h3
          · exact absurd h3.1 hc
        obtain ⟨⟨h6, h7⟩, σ', hσ', h8⟩ := hN1 i z hc
        simp only [h5, zero_add]
        refine ⟨⟨fun v => Finset.sum_nonneg fun u _ => by split_ifs; exacts [h6 _, le_rfl], ?_⟩, σ'.image (f i), hSX i σ' hσ', himg i _ σ' h6 h8⟩
        rw [fsum (f i) (N i z)]; exact h7
  refine ⟨⟨fun z => ⟨F z, hF z⟩, hFc.subtype_mk _⟩, fun x hx => ?_⟩
  change F x = x.1
  have h := hGb x hx
  rw [hFX x fun p => by rw [h]; rfl]
  funext v
  rw [h]; rfl

theorem mf {α : Type} [Fintype α] (p : α → Prop) (inst : DecidablePred p) (s : α) (h : s ∈ @Finset.filter α p inst univ) : p s :=
  (Finset.mem_filter.mp h).2

section
open Classical
theorem fin : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro j a r m X S f E hX O B R V K hS hψ hE hEX hG
  obtain ⟨ψ, hΨ, -, hl, hb⟩ := hψ
  obtain ⟨G, hGb⟩ := hG
  let ι : DS E → ↥{x : V → ℝ | x ∈ stdSimplex ℝ _ ∧ ∀ u, 0 < x u → u ∈ E.image inl} := fun x =>
    ⟨Sum.elim x.1 fun _ => 0, ⟨⟨by rintro (v | p); exacts [x.2.1.1 v, le_rfl], by
      rw [Fintype.sum_sum_type]; simpa using x.2.1.2⟩, by
      rintro (v | p) h
      · exact Finset.mem_image_of_mem _ (x.2.2 v h)
      · exact absurd h (lt_irrefl _)⟩⟩
  have hι : Continuous ι := by
    refine Continuous.subtype_mk (continuous_pi ?_) _
    rintro (v | p)
    · exact (continuous_apply v).comp continuous_subtype_val
    · exact continuous_const
  refine h1 j a r m X S f E (fun i σ hσ => (hS i σ hσ).2.2) ψ hΨ hl hb hE (fun s => s ∈ K) (fun s hs => ?_)
    (fun x => (G (ι x)).1) (continuous_subtype_val.comp (G.continuous.comp hι)) (fun x => ?_) fun x hx => ?_
  · have h2 := (mf _ _ s hs).2
    rcases h2 with h2 | h2
    · left
      obtain ⟨τ, h3, h4⟩ := Finset.mem_image.mp h2
      exact ⟨τ, h3, by convert h4⟩
    · right
      obtain ⟨i, σ, h3, h4⟩ := h2
      refine ⟨i, σ, h3, ?_⟩
      convert h4
  · obtain ⟨h2, σ, h3, h4⟩ := (G (ι x)).2
    exact ⟨h2, σ, h3, h4⟩
  · obtain ⟨u, hu, h0⟩ := hx
    exact hGb (ι x) ⟨inl u, Finset.mem_image_of_mem _ hu, h0⟩
end
end OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1.H1 := OMA.P_mo_361723_R1_H4_R1_H1_R2_H1_R1_H2_R1_H1.fin

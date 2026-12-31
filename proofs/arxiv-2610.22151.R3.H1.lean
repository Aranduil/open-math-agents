import OMAReductions.R_arxiv_2610_22151_R3

-- Credit: @GusEllerm

namespace OMA.P_arxiv_2610_22151_R3_H1

open Finset
open OMA.S_arxiv_2610_22151
open private Rows Boxes Tabloid isPartition polytabloid specht energy minEigenvalue
  from OMAStatements.S_arxiv_2610_22151

private def ws {n : ℕ} (w : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  if u < v then w u v else if v < u then w v u else 0

private lemma ws_symm {n : ℕ} (w : Fin n → Fin n → ℝ) (u v : Fin n) :
    ws w u v = ws w v u := by
  unfold ws
  split_ifs <;> try rfl
  · exfalso; exact lt_asymm ‹_› ‹_›

private lemma ws_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (u v : Fin n) : 0 ≤ ws w u v := by
  unfold ws
  split_ifs with h1 h2
  · exact hw u v h1
  · exact hw v u h2
  · exact le_rfl

private lemma ws_self {n : ℕ} (w : Fin n → Fin n → ℝ) (u : Fin n) : ws w u u = 0 := by
  simp [ws]

private lemma ws_of_lt {n : ℕ} (w : Fin n → Fin n → ℝ) {u v : Fin n} (h : u < v) :
    ws w u v = w u v := by
  simp [ws, h]

private lemma sum_W_diff {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n))
    {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) :
    let W := fun B : Finset (Fin n) => ∑ a ∈ B, ∑ b ∈ B, if a < b then w a b else 0
    W A - W ((A.erase i).erase j) + w i j =
      2 * w i j + ∑ v ∈ (A.erase i).erase j, (ws w i v + ws w j v) := by
  classical
  dsimp only
  set A' := (A.erase i).erase j with hA'_def
  have hj_e : j ∈ A.erase i := mem_erase.mpr ⟨hij.ne.symm, hj⟩
  have hA_eq : A = insert i (insert j A') := by
    rw [hA'_def, insert_erase hj_e, insert_erase hi]
  have hi_not : i ∉ insert j A' := by
    simp only [mem_insert, hA'_def, mem_erase]
    push Not
    exact ⟨hij.ne, fun _ h => (h rfl).elim⟩
  have hj_not : j ∉ A' := notMem_erase j (A.erase i)
  have hsplit : ∀ f : Fin n → ℝ, ∑ x ∈ A, f x = f i + f j + ∑ x ∈ A', f x := by
    intro f
    rw [hA_eq, sum_insert hi_not, sum_insert hj_not, add_assoc]
  rw [hsplit]
  simp_rw [hsplit]
  have h1 : (if i < i then w i i else 0) = 0 := if_neg (lt_irrefl i)
  have h2 : (if i < j then w i j else 0) = w i j := if_pos hij
  have h3 : (if j < i then w j i else 0) = 0 := if_neg (lt_asymm hij)
  have h4 : (if j < j then w j j else 0) = 0 := if_neg (lt_irrefl j)
  rw [h1, h2, h3, h4]
  have hsum_add :
      (∑ x ∈ A', (if i < x then w i x else 0)) + (∑ x ∈ A', (if x < i then w x i else 0)) =
      ∑ x ∈ A', ws w i x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hxi : x ≠ i := (mem_erase.mp (mem_erase.mp hx).2).1
    unfold ws
    by_cases hlt : i < x
    · rw [if_pos hlt, if_neg (lt_asymm hlt), add_zero, if_pos hlt]
    · have hgt : x < i := lt_of_le_of_ne (not_lt.mp hlt) hxi
      rw [if_neg hlt, if_pos hgt, zero_add, if_neg hlt]
  have hsum_add_j :
      (∑ x ∈ A', (if j < x then w j x else 0)) + (∑ x ∈ A', (if x < j then w x j else 0)) =
      ∑ x ∈ A', ws w j x := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hxj : x ≠ j := (mem_erase.mp hx).1
    unfold ws
    by_cases hlt : j < x
    · rw [if_pos hlt, if_neg (lt_asymm hlt), add_zero, if_pos hlt]
    · have hgt : x < j := lt_of_le_of_ne (not_lt.mp hlt) hxj
      rw [if_neg hlt, if_pos hgt, zero_add, if_neg hlt]
  simp only [sum_add_distrib]
  linarith

private abbrev Sect {n : ℕ} (A : Finset (Fin n)) (r : ℕ) :=
  {S : Finset (Fin n) // S ⊆ A ∧ S.card = r}

private def swapSect {n : ℕ} {A : Finset (Fin n)} {r : ℕ} (S : Sect A r)
    (u v : Fin n) (hu : u ∈ S.1) (hv : v ∈ A \ S.1) : Sect A r :=
  ⟨insert v (S.1.erase u), by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact (mem_sdiff.mp hv).1
      · exact S.2.1 (mem_of_mem_erase hx')
    · have hvn : v ∉ S.1.erase u := fun h => (mem_sdiff.mp hv).2 (mem_of_mem_erase h)
      rw [card_insert_of_notMem hvn, card_erase_of_mem hu, S.2.2]
      have hpos : 0 < S.1.card := card_pos.mpr ⟨u, hu⟩
      omega⟩

private lemma swapSect_eq_image {n : ℕ} {A : Finset (Fin n)} {r : ℕ} (S : Sect A r)
    {u v : Fin n} (hu : u ∈ S.1) (hv : v ∈ A \ S.1) :
    (swapSect S u v hu hv).1 = S.1.image (Equiv.swap u v) := by
  ext x
  simp only [swapSect, mem_insert, mem_erase, mem_image]
  have hvn : v ∉ S.1 := (mem_sdiff.mp hv).2
  have huv : u ≠ v := fun h => hvn (h ▸ hu)
  constructor
  · rintro (hxv | ⟨hxu, hxS⟩)
    · exact ⟨u, hu, by rw [hxv]; exact Equiv.swap_apply_left u v⟩
    · have hxv : x ≠ v := fun h => hvn (h ▸ hxS)
      exact ⟨x, hxS, Equiv.swap_apply_of_ne_of_ne hxu hxv⟩
  · rintro ⟨y, hyS, rfl⟩
    by_cases hyu : y = u
    · left; rw [hyu]; exact Equiv.swap_apply_left u v
    · have hyv : y ≠ v := fun h => hvn (h ▸ hyS)
      right
      rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
      exact ⟨hyu, hyS⟩

private noncomputable def tokLap {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (r : ℕ)
    (f : Sect A r → ℝ) (S : Sect A r) : ℝ :=
  ∑ u ∈ S.1.attach, ∑ v ∈ (A \ S.1).attach,
    ws w u.1 v.1 * (f S - f (swapSect S u.1 v.1 u.2 v.2))

private noncomputable def tokEnergy {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (r : ℕ)
    (f : Sect A r → ℝ) : ℝ :=
  ∑ S : Sect A r, f S * tokLap w A r f S

private lemma tokLap_linear {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (r : ℕ) :
    ∃ L : (Sect A r → ℝ) →ₗ[ℝ] (Sect A r → ℝ), ∀ f, L f = tokLap w A r f := by
  refine ⟨{
    toFun := tokLap w A r
    map_add' := fun f g => by
      funext S
      simp only [tokLap, Pi.add_apply]
      have h : ∀ (u : {x // x ∈ S.1}) (v : {x // x ∈ A \ S.1}),
          ws w u.1 v.1 * ((f S + g S) - (f (swapSect S u.1 v.1 u.2 v.2) + g (swapSect S u.1 v.1 u.2 v.2))) =
          ws w u.1 v.1 * (f S - f (swapSect S u.1 v.1 u.2 v.2)) +
          ws w u.1 v.1 * (g S - g (swapSect S u.1 v.1 u.2 v.2)) := fun _ _ => by ring
      simp_rw [h, sum_add_distrib]
    map_smul' := fun c f => by
      funext S
      simp only [tokLap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h : ∀ (u : {x // x ∈ S.1}) (v : {x // x ∈ A \ S.1}),
          ws w u.1 v.1 * (c * f S - c * f (swapSect S u.1 v.1 u.2 v.2)) =
          c * (ws w u.1 v.1 * (f S - f (swapSect S u.1 v.1 u.2 v.2))) := fun _ _ => by ring
      simp_rw [h, ← mul_sum]
  }, fun _ => rfl⟩

private lemma tokLap_symm_and_energy {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (r : ℕ)
    (f g : Sect A r → ℝ) :
    ∑ S : Sect A r, f S * tokLap w A r g S =
      ∑ u ∈ A, ∑ v ∈ A, if u < v then
        w u v * ∑ S : Sect A r,
          if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
            (f S - f (swapSect S u v h.1 h.2)) *
            (g S - g (swapSect S u v h.1 h.2))
          else 0
      else 0 := by
  classical
  have hL : ∑ S : Sect A r, f S * tokLap w A r g S =
      ∑ u ∈ A, ∑ v ∈ A, ∑ S : Sect A r,
        if h : u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1 then
          ws w u v * (f S * (g S - g (swapSect S u v h.2.2.1 (mem_sdiff.mpr ⟨h.2.1, h.2.2.2⟩))))
        else 0 := by
    have hinner : ∀ S : Sect A r, f S * tokLap w A r g S =
        ∑ u ∈ A, ∑ v ∈ A,
          if h : u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1 then
            ws w u v * (f S * (g S - g (swapSect S u v h.2.2.1 (mem_sdiff.mpr ⟨h.2.1, h.2.2.2⟩))))
          else 0 := by
      intro S
      unfold tokLap
      rw [mul_sum]
      simp_rw [mul_sum]
      rw [← sum_subset S.2.1]
      · rw [← sum_attach S.1]
        refine sum_congr rfl fun u _ => ?_
        rw [← sum_subset (sdiff_subset (s := A) (t := S.1))]
        · rw [← sum_attach (A \ S.1)]
          refine sum_congr rfl fun v _ => ?_
          have hcond : u.1 ∈ A ∧ v.1 ∈ A ∧ u.1 ∈ S.1 ∧ v.1 ∉ S.1 :=
            ⟨S.2.1 u.2, (mem_sdiff.mp v.2).1, u.2, (mem_sdiff.mp v.2).2⟩
          rw [dif_pos hcond]
          ring
        · intro v _ hvnot
          have hnot : ¬ (u.1 ∈ A ∧ v ∈ A ∧ u.1 ∈ S.1 ∧ v ∉ S.1) := fun hc =>
            hvnot (mem_sdiff.mpr ⟨hc.2.1, hc.2.2.2⟩)
          rw [dif_neg hnot]
      · intro u _ hunot
        refine sum_eq_zero fun v _ => ?_
        have hnot : ¬ (u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1) := fun hc => hunot hc.2.2.1
        rw [dif_neg hnot]
    simp_rw [hinner]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_comm
  rw [hL]
  have hpair : ∀ (u : Fin n) (hu : u ∈ A) (v : Fin n) (hv : v ∈ A), u < v →
      (∑ S : Sect A r,
        if h : u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1 then
          ws w u v * (f S * (g S - g (swapSect S u v h.2.2.1 (mem_sdiff.mpr ⟨h.2.1, h.2.2.2⟩))))
        else 0) +
      (∑ S : Sect A r,
        if h : v ∈ A ∧ u ∈ A ∧ v ∈ S.1 ∧ u ∉ S.1 then
          ws w v u * (f S * (g S - g (swapSect S v u h.2.2.1 (mem_sdiff.mpr ⟨h.2.1, h.2.2.2⟩))))
        else 0) =
      w u v * ∑ S : Sect A r,
        if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
          (f S - f (swapSect S u v h.1 h.2)) *
          (g S - g (swapSect S u v h.1 h.2))
        else 0 := by
    intro u hu v hv huv
    let σ := Equiv.swap u v
    have hσ_mem : ∀ x ∈ A, σ x ∈ A := by
      intro x hx
      dsimp only [σ]
      by_cases hxu : x = u
      · subst hxu; rw [Equiv.swap_apply_left]; exact hv
      · by_cases hxv : x = v
        · subst hxv; rw [Equiv.swap_apply_right]; exact hu
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]; exact hx
    let act : Sect A r → Sect A r := fun S =>
      ⟨S.1.image σ, by
        refine ⟨fun y hy => ?_, by rw [card_image_of_injective _ σ.injective, S.2.2]⟩
        rcases mem_image.mp hy with ⟨x, hx, rfl⟩
        exact hσ_mem x (S.2.1 hx)⟩
    have hact_inv : Function.Involutive act := fun S => by
      apply Subtype.ext
      change (S.1.image σ).image σ = S.1
      rw [image_image]
      have : (σ ∘ σ) = id := by funext x; simp [σ]
      rw [this, image_id]
    let eAct : Sect A r ≃ Sect A r := hact_inv.toPerm act
    have h2 : (∑ S : Sect A r,
        if h : v ∈ A ∧ u ∈ A ∧ v ∈ S.1 ∧ u ∉ S.1 then
          ws w v u * (f S * (g S - g (swapSect S v u h.2.2.1 (mem_sdiff.mpr ⟨h.2.1, h.2.2.2⟩))))
        else 0) =
      ∑ S : Sect A r,
        if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
          ws w u v * (f (swapSect S u v h.1 h.2) *
            (g (swapSect S u v h.1 h.2) - g S))
        else 0 := by
      rw [← Equiv.sum_comp eAct]
      refine sum_congr rfl fun S _ => ?_
      have hiff : (v ∈ A ∧ u ∈ A ∧ v ∈ (eAct S).1 ∧ u ∉ (eAct S).1) ↔ (u ∈ S.1 ∧ v ∈ A \ S.1) := by
        have heAct : (eAct S).1 = S.1.image σ := rfl
        simp only [heAct, mem_image, mem_sdiff, hu, hv, true_and]
        constructor
        · rintro ⟨⟨x, hx, hxv⟩, hnu⟩
          have hxu : x = u := by
            have := congrArg σ hxv; simp [σ] at this; exact this
          refine ⟨hxu ▸ hx, fun hvS => hnu ⟨v, hvS, Equiv.swap_apply_right u v⟩⟩
        · rintro ⟨huS, hvn⟩
          refine ⟨⟨u, huS, Equiv.swap_apply_left u v⟩, ?_⟩
          rintro ⟨x, hx, hxu⟩
          have hxv : x = v := by
            have := congrArg σ hxu; simp [σ] at this; exact this
          exact hvn (hxv ▸ hx)
      by_cases h : u ∈ S.1 ∧ v ∈ A \ S.1
      · rw [dif_pos (hiff.mpr h), dif_pos h, ws_symm]
        have hS1 : eAct S = swapSect S u v h.1 h.2 := by
          apply Subtype.ext
          exact (swapSect_eq_image S h.1 h.2).symm
        have hS2 : swapSect (eAct S) v u (hiff.mpr h).2.2.1 (mem_sdiff.mpr ⟨hu, (hiff.mpr h).2.2.2⟩) = S := by
          apply Subtype.ext
          rw [swapSect_eq_image, Equiv.swap_comm]
          exact congrArg Subtype.val (hact_inv S)
        rw [hS2, hS1]
      · rw [dif_neg (mt hiff.mp h), dif_neg h]
    rw [h2, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun S _ => ?_
    by_cases h : u ∈ S.1 ∧ v ∈ A \ S.1
    · have hc : u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1 := ⟨hu, hv, h.1, (mem_sdiff.mp h.2).2⟩
      rw [dif_pos hc, dif_pos h, dif_pos h, ws_of_lt w huv]
      ring
    · have hnc : ¬ (u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1) := fun hc =>
        h ⟨hc.2.2.1, mem_sdiff.mpr ⟨hv, hc.2.2.2⟩⟩
      rw [dif_neg hnc, dif_neg h, dif_neg h, add_zero, mul_zero]
  let F : Fin n → Fin n → ℝ := fun u v =>
    ∑ S : Sect A r,
      if h : u ∈ A ∧ v ∈ A ∧ u ∈ S.1 ∧ v ∉ S.1 then
        ws w u v * (f S * (g S - g (swapSect S u v h.2.2.1 (mem_sdiff.mpr ⟨h.2.1, h.2.2.2⟩))))
      else 0
  have hdiag : ∀ u ∈ A, F u u = 0 := fun u _ =>
    sum_eq_zero fun S _ => by
      have : ¬ (u ∈ A ∧ u ∈ A ∧ u ∈ S.1 ∧ u ∉ S.1) := fun h => h.2.2.2 h.2.2.1
      rw [dif_neg this]
  have hsplit_uv : ∑ u ∈ A, ∑ v ∈ A, F u v =
      ∑ u ∈ A, ∑ v ∈ A, if u < v then F u v + F v u else 0 := by
    have h1 : ∑ u ∈ A, ∑ v ∈ A, F u v =
        (∑ u ∈ A, ∑ v ∈ A, if u < v then F u v else 0) +
        (∑ u ∈ A, ∑ v ∈ A, if v < u then F u v else 0) := by
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      by_cases hlt : u < v
      · rw [if_pos hlt, if_neg (lt_asymm hlt), add_zero]
      · by_cases hgt : v < u
        · rw [if_neg hlt, if_pos hgt, zero_add]
        · have heq : u = v := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
          subst heq
          rw [if_neg hlt, add_zero, hdiag u hu]
    rw [h1]
    have hswap : (∑ u ∈ A, ∑ v ∈ A, if v < u then F u v else 0) =
        ∑ u ∈ A, ∑ v ∈ A, if u < v then F v u else 0 := by
      rw [sum_comm]
    rw [hswap]
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> ring
  change ∑ u ∈ A, ∑ v ∈ A, F u v = _
  rw [hsplit_uv]
  refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
  by_cases huv : u < v
  · rw [if_pos huv, if_pos huv]
    exact hpair u hu v hv huv
  · rw [if_neg huv, if_neg huv]

private lemma tokLap_symm {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (r : ℕ)
    (f g : Sect A r → ℝ) :
    ∑ S : Sect A r, f S * tokLap w A r g S = ∑ S : Sect A r, g S * tokLap w A r f S := by
  rw [tokLap_symm_and_energy, tokLap_symm_and_energy]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  split_ifs
  · congr 1
    refine sum_congr rfl fun S _ => ?_
    split_ifs
    · ring
    · rfl
  · rfl

private lemma tokEnergy_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (A : Finset (Fin n)) (r : ℕ) (f : Sect A r → ℝ) :
    0 ≤ tokEnergy w A r f := by
  unfold tokEnergy
  rw [tokLap_symm_and_energy]
  refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
  split_ifs with huv
  · refine mul_nonneg (hw u v huv) (sum_nonneg fun S _ => ?_)
    split_ifs
    · exact mul_self_nonneg _
    · exact le_rfl
  · exact le_rfl

private lemma exists_max_eigenvector {α : Type*} [Fintype α]
    (W : Submodule ℝ (α → ℝ)) (L : (α → ℝ) →ₗ[ℝ] (α → ℝ))
    (hW_inv : ∀ v ∈ W, L v ∈ W)
    (hL_symm : ∀ u v : α → ℝ, ∑ i, u i * L v i = ∑ i, v i * L u i)
    (hW_ne : ∃ v ∈ W, v ≠ 0) :
    ∃ v ∈ W, (∑ i, (v i) ^ 2 = 1) ∧
      (∀ u ∈ W, ∑ i, u i * L u i ≤ (∑ i, v i * L v i) * ∑ i, (u i) ^ 2) ∧
      L v = (∑ i, v i * L v i) • v := by
  let S : Set (α → ℝ) := {v | v ∈ W ∧ ∑ i, (v i) ^ 2 = 1}
  have hS_ne : S.Nonempty := by
    obtain ⟨v0, hv0W, hv0ne⟩ := hW_ne
    have hnorm_pos : 0 < ∑ i, (v0 i) ^ 2 := by
      have hex : ∃ i, v0 i ≠ 0 := by
        by_contra h; push Not at h; exact hv0ne (funext h)
      obtain ⟨i, hi⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (single_le_sum (fun j _ => sq_nonneg (v0 j)) (mem_univ i))
    let c := (Real.sqrt (∑ i, (v0 i) ^ 2))⁻¹
    refine ⟨c • v0, W.smul_mem c hv0W, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
    have hsq : c ^ 2 = (∑ i, (v0 i) ^ 2)⁻¹ := by
      dsimp only [c]
      rw [inv_pow, Real.sq_sqrt hnorm_pos.le]
    rw [hsq, inv_mul_cancel₀ hnorm_pos.ne']
  have hS_closed : IsClosed S := by
    have hW_closed : IsClosed (W : Set (α → ℝ)) := Submodule.closed_of_finiteDimensional W
    have h1_closed : IsClosed {v : α → ℝ | ∑ i, (v i) ^ 2 = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    exact hW_closed.inter h1_closed
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hle : (v i) ^ 2 ≤ 1 := by
      rw [← hv.2]
      exact single_le_sum (fun j _ => sq_nonneg (v j)) (mem_univ i)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (v i), abs_nonneg (v i)]
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hcont : Continuous (fun v : α → ℝ => ∑ i, v i * L v i) := by
    have hLc : Continuous L := LinearMap.continuous_of_finiteDimensional L
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul ((continuous_apply i).comp hLc)
  obtain ⟨v, hvS, hvMax⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  set lam : ℝ := ∑ i, v i * L v i with hlam_def
  have hbound : ∀ u ∈ W, ∑ i, u i * L u i ≤ lam * ∑ i, (u i) ^ 2 := by
    intro u huW
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hnorm_pos : 0 < ∑ i, (u i) ^ 2 := by
        have hex : ∃ i, u i ≠ 0 := by
          by_contra h; push Not at h; exact hu0 (funext h)
        obtain ⟨i, hi⟩ := hex
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (single_le_sum (fun j _ => sq_nonneg (u j)) (mem_univ i))
      let c := (Real.sqrt (∑ i, (u i) ^ 2))⁻¹
      have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hnorm_pos)
      have hc2 : c ^ 2 = (∑ i, (u i) ^ 2)⁻¹ := by
        dsimp only [c]; rw [inv_pow, Real.sq_sqrt hnorm_pos.le]
      have hcu_mem : c • u ∈ S := by
        refine ⟨W.smul_mem c huW, ?_⟩
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, hc2]
        exact inv_mul_cancel₀ hnorm_pos.ne'
      have hle : ∑ i, (c • u) i * L (c • u) i ≤ lam := hvMax hcu_mem
      have hlhs : ∑ i, (c • u) i * L (c • u) i = c ^ 2 * ∑ i, u i * L u i := by
        simp only [map_smul, Pi.smul_apply, smul_eq_mul]
        have : ∀ i, c * u i * (c * L u i) = c ^ 2 * (u i * L u i) := fun _ => by ring
        simp_rw [this, ← mul_sum]
      rw [hlhs, hc2] at hle
      have := mul_le_mul_of_nonneg_right hle hnorm_pos.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hnorm_pos.ne'] at this
  have heig : L v = lam • v := by
    let r : α → ℝ := lam • v - L v
    have hrW : r ∈ W := W.sub_mem (W.smul_mem lam hvS.1) (hW_inv v hvS.1)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (lam * (∑ i, (r i) ^ 2) - ∑ i, r i * L r i) +
        2 * t * (∑ i, (r i) ^ 2) := by
      intro t
      have h := hbound (v + t • r) (W.add_mem hvS.1 (W.smul_mem t hrW))
      have hlhs : ∑ i, (v + t • r) i * L (v + t • r) i =
          lam + 2 * t * (∑ i, r i * L v i) + t ^ 2 * (∑ i, r i * L r i) := by
        have hcross : ∑ i, v i * L r i = ∑ i, r i * L v i := hL_symm v r
        have hpt : ∀ i, (v + t • r) i * L (v + t • r) i =
            v i * L v i + t * (v i * L r i) + t * (r i * L v i) + t ^ 2 * (r i * L r i) := by
          intro i
          simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
        rw [hcross, ← hlam_def]
        ring
      have hrhs : ∑ i, ((v + t • r) i) ^ 2 =
          1 + 2 * t * (∑ i, r i * v i) + t ^ 2 * (∑ i, (r i) ^ 2) := by
        have hpt : ∀ i, ((v + t • r) i) ^ 2 =
            (v i) ^ 2 + 2 * t * (r i * v i) + t ^ 2 * (r i) ^ 2 := by
          intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, sum_add_distrib, ← mul_sum]
        rw [hvS.2]
      have hr_sq : ∑ i, (r i) ^ 2 = lam * (∑ i, r i * v i) - ∑ i, r i * L v i := by
        have hpt : ∀ i, (r i) ^ 2 = lam * (r i * v i) - r i * L v i := by
          intro i; dsimp only [r]; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        simp_rw [hpt, sum_sub_distrib, ← mul_sum]
      rw [hlhs, hrhs] at h
      have hdiff_id :
          t ^ 2 * (lam * (∑ i, (r i) ^ 2) - ∑ i, r i * L r i) + 2 * t * (∑ i, (r i) ^ 2) =
          lam * (1 + 2 * t * (∑ i, r i * v i) + t ^ 2 * (∑ i, (r i) ^ 2)) -
          (lam + 2 * t * (∑ i, r i * L v i) + t ^ 2 * (∑ i, r i * L r i)) := by
        rw [hr_sq]; ring
      linarith
    have hr0 : ∑ i, (r i) ^ 2 = 0 := by
      set A := lam * (∑ i, (r i) ^ 2) - ∑ i, r i * L r i
      set B := ∑ i, (r i) ^ 2
      have hB_nn : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg (r i)
      by_contra hne
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hne)
      let t := -B / (|A| + 1)
      have hden : 0 < |A| + 1 := by linarith [abs_nonneg A]
      have hqt := hquad t
      have h1 : t ^ 2 * A ≤ t ^ 2 * |A| :=
        mul_le_mul_of_nonneg_left (le_abs_self A) (sq_nonneg t)
      have h2 : t ^ 2 * |A| + 2 * t * B < 0 := by
        have ht2 : t ^ 2 * |A| + 2 * t * B =
            -(B ^ 2 * (|A| + 2) / (|A| + 1) ^ 2) := by
          dsimp only [t]; field_simp [hden.ne']; ring
        rw [ht2]
        have hnum : 0 < B ^ 2 * (|A| + 2) := by nlinarith [abs_nonneg A]
        have hden2 : 0 < (|A| + 1) ^ 2 := sq_pos_of_pos hden
        have := div_pos hnum hden2
        linarith
      linarith
    funext i
    have hi0 : (r i) ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (r j)).mp hr0 i (mem_univ i)
    have hri : r i = 0 := sq_eq_zero_iff.mp hi0
    dsimp only [r] at hri
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hri ⊢
    linarith
  exact ⟨v, hvS.1, hvS.2, hbound, heig⟩

private noncomputable def muSec {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (r : ℕ) : ℝ :=
  sSup ({0} ∪ {val | ∃ f : Sect A r → ℝ, ∑ S, (f S) ^ 2 = 1 ∧ val = tokEnergy w A r f})

private lemma muSec_bddAbove {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (A : Finset (Fin n)) (r : ℕ) :
    BddAbove ({0} ∪ {val | ∃ f : Sect A r → ℝ, ∑ S, (f S) ^ 2 = 1 ∧ val = tokEnergy w A r f}) := by
  let B := ∑ u ∈ A, ∑ v ∈ A, if u < v then 4 * w u v else 0
  refine ⟨max 0 B, ?_⟩
  rintro val (rfl | ⟨f, hf1, rfl⟩)
  · exact le_max_left _ _
  · refine le_trans ?_ (le_max_right 0 B)
    unfold tokEnergy
    rw [tokLap_symm_and_energy]
    refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
    split_ifs with huv
    · have hsum_le : ∑ S : Sect A r,
          (if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
            (f S - f (swapSect S u v h.1 h.2)) *
            (f S - f (swapSect S u v h.1 h.2))
          else 0) ≤ 4 := by
        calc _ ≤ ∑ S : Sect A r,
              (if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
                2 * (f S) ^ 2 + 2 * (f (swapSect S u v h.1 h.2)) ^ 2
              else 0) := by
              refine sum_le_sum fun S _ => ?_
              split_ifs with h
              · nlinarith [sq_nonneg (f S + f (swapSect S u v h.1 h.2))]
              · exact le_rfl
          _ ≤ ∑ S : Sect A r, (2 * (f S) ^ 2) +
              ∑ S : Sect A r, (if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
                2 * (f (swapSect S u v h.1 h.2)) ^ 2 else 0) := by
              rw [← sum_add_distrib]
              refine sum_le_sum fun S _ => ?_
              split_ifs
              · exact le_rfl
              · linarith [sq_nonneg (f S)]
          _ ≤ 2 * (∑ S : Sect A r, (f S) ^ 2) + 2 * (∑ S : Sect A r, (f S) ^ 2) := by
              rw [← mul_sum]
              refine add_le_add le_rfl ?_
              rw [mul_sum]
              let σ := Equiv.swap u v
              have hσ_mem : ∀ x ∈ A, σ x ∈ A := fun x hx => by
                dsimp only [σ]
                by_cases h1 : x = u
                · subst h1; rw [Equiv.swap_apply_left]; exact hv
                · by_cases h2 : x = v
                  · subst h2; rw [Equiv.swap_apply_right]; exact hu
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hx
              let act : Sect A r → Sect A r := fun S =>
                ⟨S.1.image σ, ⟨fun y hy => by
                  rcases mem_image.mp hy with ⟨x, hx, rfl⟩; exact hσ_mem x (S.2.1 hx),
                  by rw [card_image_of_injective _ σ.injective, S.2.2]⟩⟩
              have hinv : Function.Involutive act := fun S => by
                apply Subtype.ext
                change (S.1.image σ).image σ = S.1
                rw [image_image]
                have : σ ∘ σ = id := by funext x; simp [σ]
                rw [this, image_id]
              have hsum_act : ∑ S : Sect A r, 2 * (f (act S)) ^ 2 =
                  ∑ S : Sect A r, 2 * (f S) ^ 2 :=
                Equiv.sum_comp hinv.toPerm (fun S => 2 * (f S) ^ 2)
              rw [← hsum_act]
              refine sum_le_sum fun S _ => ?_
              split_ifs with h
              · have heq : act S = swapSect S u v h.1 h.2 := by
                  apply Subtype.ext
                  exact (swapSect_eq_image S h.1 h.2).symm
                rw [heq]
              · exact mul_nonneg zero_le_two (sq_nonneg _)
          _ = 4 := by rw [hf1]; ring
      have := mul_le_mul_of_nonneg_left hsum_le (hw u v huv)
      linarith
    · exact le_rfl

private lemma muSec_nonneg {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (A : Finset (Fin n)) (r : ℕ) : 0 ≤ muSec w A r :=
  le_csSup (muSec_bddAbove w hw A r) (Or.inl rfl)

private lemma tokEnergy_le_muSec {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (A : Finset (Fin n)) (r : ℕ) (f : Sect A r → ℝ) :
    tokEnergy w A r f ≤ muSec w A r * ∑ S : Sect A r, (f S) ^ 2 := by
  by_cases hf0 : f = 0
  · subst hf0; simp [tokEnergy, tokLap]
  · have hpos : 0 < ∑ S : Sect A r, (f S) ^ 2 := by
      have hex : ∃ S, f S ≠ 0 := by by_contra h; push Not at h; exact hf0 (funext h)
      obtain ⟨S, hS⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hS)
        (single_le_sum (fun T _ => sq_nonneg (f T)) (mem_univ S))
    let c := (Real.sqrt (∑ S : Sect A r, (f S) ^ 2))⁻¹
    have hc2 : c ^ 2 = (∑ S : Sect A r, (f S) ^ 2)⁻¹ := by
      dsimp only [c]; rw [inv_pow, Real.sq_sqrt hpos.le]
    have hnorm : ∑ S : Sect A r, ((c • f) S) ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum, hc2]
      exact inv_mul_cancel₀ hpos.ne'
    have hle : tokEnergy w A r (c • f) ≤ muSec w A r :=
      le_csSup (muSec_bddAbove w hw A r) (Or.inr ⟨c • f, hnorm, rfl⟩)
    obtain ⟨L, hL⟩ := tokLap_linear w A r
    have hscale : tokEnergy w A r (c • f) = c ^ 2 * tokEnergy w A r f := by
      unfold tokEnergy
      simp_rw [← hL, map_smul, Pi.smul_apply, smul_eq_mul]
      have hpt : ∀ S : Sect A r, c * f S * (c * L f S) = c ^ 2 * (f S * L f S) := fun _ => by ring
      simp_rw [hpt, ← mul_sum]
    rw [hscale, hc2] at hle
    have := mul_le_mul_of_nonneg_right hle hpos.le
    rwa [inv_mul_eq_div, div_mul_cancel₀ _ hpos.ne'] at this

private lemma muSec_zero {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) :
    muSec w A 0 = 0 := by
  have hset : ({0} ∪ {val | ∃ f : Sect A 0 → ℝ, ∑ S, (f S) ^ 2 = 1 ∧ val = tokEnergy w A 0 f}) = {0} := by
    ext val
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
    rintro ⟨f, _, rfl⟩
    unfold tokEnergy tokLap
    refine sum_eq_zero fun S _ => ?_
    have hSe : S.1 = ∅ := card_eq_zero.mp S.2.2
    have : S.1.attach = ∅ := by simp [hSe]
    simp [this]
  unfold muSec
  rw [hset, csSup_singleton]

private noncomputable def mu {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) (k : ℕ) : ℝ :=
  (range (k + 1)).sup' ⟨0, mem_range.mpr (Nat.succ_pos k)⟩ (fun r => muSec w A r)

private lemma mu_zero {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) :
    mu w A 0 = 0 := by
  simp [mu, muSec_zero]

private lemma muSec_le_mu {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n)) {r k : ℕ} (hrk : r ≤ k) :
    muSec w A r ≤ mu w A k :=
  le_sup' (fun j => muSec w A j) (mem_range.mpr (by omega))

private def addElemSect {n : ℕ} {A B : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r)
    (a : Fin n) (ha : a ∈ A) (haB : a ∉ B) (hBA : B ⊆ A) (S' : Sect B (r - 1)) : Sect A r :=
  ⟨insert a S'.1, ⟨fun x hx => by
      rcases mem_insert.mp hx with rfl | hx'
      · exact ha
      · exact hBA (S'.2.1 hx'),
    by
      have han : a ∉ S'.1 := fun h => haB (S'.2.1 h)
      rw [card_insert_of_notMem han, S'.2.2]
      omega⟩⟩

private def ins2Sect {n : ℕ} {A : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r)
    {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (S' : Sect ((A.erase i).erase j) (r - 1)) (v : Fin n) (hvS : v ∈ S'.1) : Sect A r :=
  ⟨insert i (insert j (S'.1.erase v)), by
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases mem_insert.mp hx with rfl | hx1
      · exact hi
      · rcases mem_insert.mp hx1 with rfl | hx2
        · exact hj
        · exact mem_of_mem_erase (mem_of_mem_erase (S'.2.1 (mem_of_mem_erase hx2)))
    · have hi' : i ∉ insert j (S'.1.erase v) := fun hm => by
        rcases mem_insert.mp hm with rfl | hm'
        · exact hij rfl
        · exact (mem_erase.mp (mem_erase.mp (S'.2.1 (mem_of_mem_erase hm'))).2).1 rfl
      have hj' : j ∉ S'.1.erase v := fun hm =>
        notMem_erase j (A.erase i) (S'.2.1 (mem_of_mem_erase hm))
      rw [card_insert_of_notMem hi', card_insert_of_notMem hj', card_erase_of_mem hvS, S'.2.2]
      have hpos' : 0 < S'.1.card := card_pos.mpr ⟨v, hvS⟩
      omega⟩

private def ins1Sect {n : ℕ} {A : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r)
    {i j : Fin n} (S' : Sect ((A.erase i).erase j) (r - 1))
    (v : Fin n) (hvA' : v ∈ (A.erase i).erase j) (hvS : v ∉ S'.1) : Sect A r :=
  ⟨insert v S'.1, by
    refine ⟨fun x hx => ?_, by rw [card_insert_of_notMem hvS, S'.2.2]; omega⟩
    rcases mem_insert.mp hx with rfl | hx'
    · exact mem_of_mem_erase (mem_of_mem_erase hvA')
    · exact mem_of_mem_erase (mem_of_mem_erase (S'.2.1 hx'))⟩

private def zFunDef {n : ℕ} {A : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r) (f : Sect A r → ℝ)
    (a b : Fin n) (ha : a ∈ A) (hb : b ∈ A) (_hab : a ≠ b) :
    Sect ((A.erase a).erase b) (r - 1) → ℝ := fun S' =>
  f (addElemSect hr a ha (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
      (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S') -
  f (addElemSect hr b hb (notMem_erase b (A.erase a))
      (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S')

private noncomputable def zNormDef {n : ℕ} {A : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r) (f : Sect A r → ℝ)
    (a b : Fin n) : ℝ := by
  classical
  exact if h : a ∈ A ∧ b ∈ A ∧ a ≠ b then
    ∑ S' : Sect ((A.erase a).erase b) (r - 1), (zFunDef hr f a b h.1 h.2.1 h.2.2 S') ^ 2
  else 0

private noncomputable def crossTerm {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n))
    (r : ℕ) (hr : 1 ≤ r) (f : Sect A r → ℝ) {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j)
    (v : Fin n) (hvA' : v ∈ (A.erase i).erase j) (S' : Sect ((A.erase i).erase j) (r - 1)) : ℝ := by
  classical
  let Si := addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
    (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S'
  let Sj := addElemSect hr j hj (notMem_erase j (A.erase i))
    (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S'
  exact if hvS : v ∈ S'.1 then
    ws w v j * (f Si - f (ins2Sect hr hi hj hij S' v hvS)) -
    ws w v i * (f Sj - f (ins2Sect hr hi hj hij S' v hvS))
  else
    ws w i v * (f Si - f (ins1Sect hr S' v hvA' hvS)) -
    ws w j v * (f Sj - f (ins1Sect hr S' v hvA' hvS))

private lemma one_edge_diff_eq {n : ℕ} (w : Fin n → Fin n → ℝ) (A : Finset (Fin n))
    (r : ℕ) (hr : 1 ≤ r) (f : Sect A r → ℝ) (lam : ℝ)
    (hlap_eq : ∀ S : Sect A r, tokLap w A r f S = lam * f S)
    {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j)
    (S' : Sect ((A.erase i).erase j) (r - 1)) :
    let A' := (A.erase i).erase j
    let z := zFunDef hr f i j hi hj hij.ne
    lam * z S' = tokLap w A' (r - 1) z S' + 2 * w i j * z S' +
      ∑ v ∈ A'.attach, crossTerm w A r hr f hi hj hij.ne v.1 v.2 S' := by
  classical
  dsimp only
  let A' := (A.erase i).erase j
  let z : Sect A' (r - 1) → ℝ := zFunDef hr f i j hi hj hij.ne
  let Si := addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
    (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S'
  let Sj := addElemSect hr j hj (notMem_erase j (A.erase i))
    (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S'
  have hli := hlap_eq Si
  have hlj := hlap_eq Sj
  have hLHS : lam * z S' = tokLap w A r f Si - tokLap w A r f Sj := by
    dsimp only [z, zFunDef]; linarith
  rw [hLHS]
  have hi_notS' : i ∉ S'.1 := fun h => (mem_erase.mp (mem_erase.mp (S'.2.1 h)).2).1 rfl
  have hj_notS' : j ∉ S'.1 := fun h => notMem_erase j (A.erase i) (S'.2.1 h)
  have hASi : A \ Si.1 = insert j (A' \ S'.1) := by
    ext x
    simp only [mem_sdiff, mem_insert, A', mem_erase, Si, addElemSect]
    by_cases hxj : x = j
    · subst hxj; simp [hj, hij.ne.symm, hj_notS']
    · by_cases hxi : x = i
      · subst hxi; simp [hij.ne]
      · simp [hxj, hxi]
  have hASj : A \ Sj.1 = insert i (A' \ S'.1) := by
    ext x
    simp only [mem_sdiff, mem_insert, A', mem_erase, Sj, addElemSect]
    by_cases hxi : x = i
    · subst hxi; simp [hi, hij.ne, hi_notS']
    · by_cases hxj : x = j
      · subst hxj; simp [hij.ne.symm]
      · simp [hxi, hxj]
  have expand_Si : tokLap w A r f Si =
      (∑ u ∈ S'.1.attach, ∑ v ∈ (A' \ S'.1).attach,
        ws w u.1 v.1 * (f Si - f (addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (swapSect S' u.1 v.1 u.2 v.2)))) +
      w i j * z S' +
      (∑ v ∈ (A' \ S'.1).attach,
        ws w i v.1 * (f Si - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))) +
      (∑ u ∈ S'.1.attach,
        ws w u.1 j * (f Si - f (ins2Sect hr hi hj hij.ne S' u.1 u.2))) := by
    unfold tokLap
    let gSi (u : {x // x ∈ Si.1}) (v : {x // x ∈ A \ Si.1}) : ℝ :=
      ws w u.1 v.1 * (f Si - f (swapSect Si u.1 v.1 u.2 v.2))
    have hu_split : ∀ F : Fin n → ℝ, ∑ u ∈ Si.1, F u = F i + ∑ u ∈ S'.1, F u :=
      fun F => sum_insert hi_notS'
    have hv_split : ∀ F : Fin n → ℝ, ∑ v ∈ A \ Si.1, F v = F j + ∑ v ∈ A' \ S'.1, F v := fun F => by
      rw [hASi, sum_insert (fun hm => notMem_erase j (A.erase i) (mem_sdiff.mp hm).1)]
    have hre : ∑ u ∈ Si.1.attach, ∑ v ∈ (A \ Si.1).attach, gSi u v =
        ∑ u ∈ Si.1, ∑ v ∈ A \ Si.1,
          if hu : u ∈ Si.1 then if hv : v ∈ A \ Si.1 then gSi ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
      rw [← sum_attach Si.1]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_attach (A \ Si.1)]
      refine sum_congr rfl fun v _ => by simp [u.2, v.2]
    rw [hre, hu_split]
    simp_rw [hv_split]
    have hiSi : i ∈ Si.1 := mem_insert_self i S'.1
    have hjASi : j ∈ A \ Si.1 := by rw [hASi]; exact mem_insert_self j _
    have h1_simp : (if hu : i ∈ Si.1 then if hv : j ∈ A \ Si.1 then gSi ⟨i, hu⟩ ⟨j, hv⟩ else 0 else 0) =
        w i j * z S' := by
      rw [dif_pos hiSi, dif_pos hjASi]
      dsimp only [gSi, z, zFunDef]
      rw [ws_of_lt w hij]
      have hsw : swapSect Si i j hiSi hjASi = Sj := by
        apply Subtype.ext
        change insert j ((insert i S'.1).erase i) = insert j S'.1
        rw [erase_insert hi_notS']
      rw [hsw]
    have h2_simp : (∑ v ∈ A' \ S'.1, if hu : i ∈ Si.1 then if hv : v ∈ A \ Si.1 then gSi ⟨i, hu⟩ ⟨v, hv⟩ else 0 else 0) =
        ∑ v ∈ (A' \ S'.1).attach,
          ws w i v.1 * (f Si - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2)) := by
      rw [← sum_attach (A' \ S'.1)]
      refine sum_congr rfl fun v _ => ?_
      have hvASi : v.1 ∈ A \ Si.1 := by rw [hASi]; exact mem_insert_of_mem v.2
      rw [dif_pos hiSi, dif_pos hvASi]
      dsimp only [gSi]
      congr 2; congr 1
      apply Subtype.ext
      change insert v.1 ((insert i S'.1).erase i) = insert v.1 S'.1
      rw [erase_insert hi_notS']
    have h3_simp : (∑ u ∈ S'.1, if hu : u ∈ Si.1 then if hv : j ∈ A \ Si.1 then gSi ⟨u, hu⟩ ⟨j, hv⟩ else 0 else 0) =
        ∑ u ∈ S'.1.attach, ws w u.1 j * (f Si - f (ins2Sect hr hi hj hij.ne S' u.1 u.2)) := by
      rw [← sum_attach S'.1]
      refine sum_congr rfl fun u _ => ?_
      have huSi : u.1 ∈ Si.1 := mem_insert_of_mem u.2
      rw [dif_pos huSi, dif_pos hjASi]
      dsimp only [gSi]
      congr 2; congr 1
      apply Subtype.ext
      change insert j ((insert i S'.1).erase u.1) = insert i (insert j (S'.1.erase u.1))
      have hui : u.1 ≠ i := fun h => by have hm := u.2; rw [h] at hm; exact hi_notS' hm
      rw [erase_insert_of_ne hui.symm, insert_comm]
    have h4_simp : (∑ u ∈ S'.1, ∑ v ∈ A' \ S'.1,
        if hu : u ∈ Si.1 then if hv : v ∈ A \ Si.1 then gSi ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0) =
        ∑ u ∈ S'.1.attach, ∑ v ∈ (A' \ S'.1).attach,
          ws w u.1 v.1 * (f Si - f (addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (swapSect S' u.1 v.1 u.2 v.2))) := by
      rw [← sum_attach S'.1]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_attach (A' \ S'.1)]
      refine sum_congr rfl fun v _ => ?_
      have huSi : u.1 ∈ Si.1 := mem_insert_of_mem u.2
      have hvASi : v.1 ∈ A \ Si.1 := by rw [hASi]; exact mem_insert_of_mem v.2
      rw [dif_pos huSi, dif_pos hvASi]
      dsimp only [gSi]
      congr 2; congr 1
      apply Subtype.ext
      change insert v.1 ((insert i S'.1).erase u.1) = insert i (insert v.1 (S'.1.erase u.1))
      have hui : u.1 ≠ i := fun h => by have hm := u.2; rw [h] at hm; exact hi_notS' hm
      rw [erase_insert_of_ne hui.symm, insert_comm]
    rw [sum_add_distrib, h1_simp, h2_simp, h3_simp, h4_simp]
    ring
  have expand_Sj : tokLap w A r f Sj =
      (∑ u ∈ S'.1.attach, ∑ v ∈ (A' \ S'.1).attach,
        ws w u.1 v.1 * (f Sj - f (addElemSect hr j hj (notMem_erase j (A.erase i))
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (swapSect S' u.1 v.1 u.2 v.2)))) -
      w i j * z S' +
      (∑ v ∈ (A' \ S'.1).attach,
        ws w j v.1 * (f Sj - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))) +
      (∑ u ∈ S'.1.attach,
        ws w u.1 i * (f Sj - f (ins2Sect hr hi hj hij.ne S' u.1 u.2))) := by
    unfold tokLap
    let gSj (u : {x // x ∈ Sj.1}) (v : {x // x ∈ A \ Sj.1}) : ℝ :=
      ws w u.1 v.1 * (f Sj - f (swapSect Sj u.1 v.1 u.2 v.2))
    have hu_split : ∀ F : Fin n → ℝ, ∑ u ∈ Sj.1, F u = F j + ∑ u ∈ S'.1, F u :=
      fun F => sum_insert hj_notS'
    have hv_split : ∀ F : Fin n → ℝ, ∑ v ∈ A \ Sj.1, F v = F i + ∑ v ∈ A' \ S'.1, F v := fun F => by
      rw [hASj, sum_insert (fun hm => (mem_erase.mp (mem_erase.mp (mem_sdiff.mp hm).1).2).1 rfl)]
    have hre : ∑ u ∈ Sj.1.attach, ∑ v ∈ (A \ Sj.1).attach, gSj u v =
        ∑ u ∈ Sj.1, ∑ v ∈ A \ Sj.1,
          if hu : u ∈ Sj.1 then if hv : v ∈ A \ Sj.1 then gSj ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
      rw [← sum_attach Sj.1]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_attach (A \ Sj.1)]
      refine sum_congr rfl fun v _ => by simp [u.2, v.2]
    rw [hre, hu_split]
    simp_rw [hv_split]
    have hjSj : j ∈ Sj.1 := mem_insert_self j S'.1
    have hiASj : i ∈ A \ Sj.1 := by rw [hASj]; exact mem_insert_self i _
    have h1_simp : (if hu : j ∈ Sj.1 then if hv : i ∈ A \ Sj.1 then gSj ⟨j, hu⟩ ⟨i, hv⟩ else 0 else 0) =
        - (w i j * z S') := by
      rw [dif_pos hjSj, dif_pos hiASj]
      dsimp only [gSj, z, zFunDef]
      rw [ws_symm, ws_of_lt w hij]
      have hsw : swapSect Sj j i hjSj hiASj = Si := by
        apply Subtype.ext
        change insert i ((insert j S'.1).erase j) = insert i S'.1
        rw [erase_insert hj_notS']
      rw [hsw]; ring
    have h2_simp : (∑ v ∈ A' \ S'.1, if hu : j ∈ Sj.1 then if hv : v ∈ A \ Sj.1 then gSj ⟨j, hu⟩ ⟨v, hv⟩ else 0 else 0) =
        ∑ v ∈ (A' \ S'.1).attach,
          ws w j v.1 * (f Sj - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2)) := by
      rw [← sum_attach (A' \ S'.1)]
      refine sum_congr rfl fun v _ => ?_
      have hvASj : v.1 ∈ A \ Sj.1 := by rw [hASj]; exact mem_insert_of_mem v.2
      rw [dif_pos hjSj, dif_pos hvASj]
      dsimp only [gSj]
      congr 2; congr 1
      apply Subtype.ext
      change insert v.1 ((insert j S'.1).erase j) = insert v.1 S'.1
      rw [erase_insert hj_notS']
    have h3_simp : (∑ u ∈ S'.1, if hu : u ∈ Sj.1 then if hv : i ∈ A \ Sj.1 then gSj ⟨u, hu⟩ ⟨i, hv⟩ else 0 else 0) =
        ∑ u ∈ S'.1.attach, ws w u.1 i * (f Sj - f (ins2Sect hr hi hj hij.ne S' u.1 u.2)) := by
      rw [← sum_attach S'.1]
      refine sum_congr rfl fun u _ => ?_
      have huSj : u.1 ∈ Sj.1 := mem_insert_of_mem u.2
      rw [dif_pos huSj, dif_pos hiASj]
      dsimp only [gSj]
      congr 2; congr 1
      apply Subtype.ext
      change insert i ((insert j S'.1).erase u.1) = insert i (insert j (S'.1.erase u.1))
      have huj : u.1 ≠ j := fun h => by have hm := u.2; rw [h] at hm; exact hj_notS' hm
      rw [erase_insert_of_ne huj.symm]
    have h4_simp : (∑ u ∈ S'.1, ∑ v ∈ A' \ S'.1,
        if hu : u ∈ Sj.1 then if hv : v ∈ A \ Sj.1 then gSj ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0) =
        ∑ u ∈ S'.1.attach, ∑ v ∈ (A' \ S'.1).attach,
          ws w u.1 v.1 * (f Sj - f (addElemSect hr j hj (notMem_erase j (A.erase i))
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (swapSect S' u.1 v.1 u.2 v.2))) := by
      rw [← sum_attach S'.1]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_attach (A' \ S'.1)]
      refine sum_congr rfl fun v _ => ?_
      have huSj : u.1 ∈ Sj.1 := mem_insert_of_mem u.2
      have hvASj : v.1 ∈ A \ Sj.1 := by rw [hASj]; exact mem_insert_of_mem v.2
      rw [dif_pos huSj, dif_pos hvASj]
      dsimp only [gSj]
      congr 2; congr 1
      apply Subtype.ext
      change insert v.1 ((insert j S'.1).erase u.1) = insert j (insert v.1 (S'.1.erase u.1))
      have huj : u.1 ≠ j := fun h => by have hm := u.2; rw [h] at hm; exact hj_notS' hm
      rw [erase_insert_of_ne huj.symm, insert_comm]
    rw [sum_add_distrib, h1_simp, h2_simp, h3_simp, h4_simp]
    ring
  rw [expand_Si, expand_Sj]
  have hlap_z : tokLap w A' (r - 1) z S' =
      (∑ u ∈ S'.1.attach, ∑ v ∈ (A' \ S'.1).attach,
        ws w u.1 v.1 * (f Si - f (addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (swapSect S' u.1 v.1 u.2 v.2)))) -
      (∑ u ∈ S'.1.attach, ∑ v ∈ (A' \ S'.1).attach,
        ws w u.1 v.1 * (f Sj - f (addElemSect hr j hj (notMem_erase j (A.erase i))
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (swapSect S' u.1 v.1 u.2 v.2)))) := by
    unfold tokLap
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    dsimp only [z, zFunDef, Si, Sj]
    ring
  have hsum_part :
      (∑ v ∈ A'.attach, crossTerm w A r hr f hi hj hij.ne v.1 v.2 S') =
      (∑ u ∈ S'.1.attach, ws w u.1 j * (f Si - f (ins2Sect hr hi hj hij.ne S' u.1 u.2))) -
      (∑ u ∈ S'.1.attach, ws w u.1 i * (f Sj - f (ins2Sect hr hi hj hij.ne S' u.1 u.2))) +
      (∑ v ∈ (A' \ S'.1).attach,
        ws w i v.1 * (f Si - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))) -
      (∑ v ∈ (A' \ S'.1).attach,
        ws w j v.1 * (f Sj - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))) := by
    have hLift : ∑ v ∈ A'.attach, crossTerm w A r hr f hi hj hij.ne v.1 v.2 S' =
        ∑ v ∈ A', if hv : v ∈ A' then crossTerm w A r hr f hi hj hij.ne v hv S' else 0 := by
      rw [← sum_attach A']
      refine sum_congr rfl fun v _ => by rw [dif_pos v.2]
    rw [hLift, ← sum_sdiff S'.2.1]
    have h1 : (∑ v ∈ S'.1, if hv : v ∈ A' then crossTerm w A r hr f hi hj hij.ne v hv S' else 0) =
        (∑ u ∈ S'.1.attach, ws w u.1 j * (f Si - f (ins2Sect hr hi hj hij.ne S' u.1 u.2))) -
        (∑ u ∈ S'.1.attach, ws w u.1 i * (f Sj - f (ins2Sect hr hi hj hij.ne S' u.1 u.2))) := by
      rw [← sum_sub_distrib, ← sum_attach S'.1]
      refine sum_congr rfl fun u _ => ?_
      rw [dif_pos (S'.2.1 u.2)]
      dsimp only [crossTerm, Si, Sj]
      rw [dif_pos u.2]
    have h2 : (∑ v ∈ A' \ S'.1, if hv : v ∈ A' then crossTerm w A r hr f hi hj hij.ne v hv S' else 0) =
        (∑ v ∈ (A' \ S'.1).attach,
          ws w i v.1 * (f Si - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))) -
        (∑ v ∈ (A' \ S'.1).attach,
          ws w j v.1 * (f Sj - f (ins1Sect hr S' v.1 (mem_sdiff.mp v.2).1 (mem_sdiff.mp v.2).2))) := by
      rw [← sum_sub_distrib, ← sum_attach (A' \ S'.1)]
      refine sum_congr rfl fun v _ => ?_
      rw [dif_pos (mem_sdiff.mp v.2).1]
      dsimp only [crossTerm, Si, Sj]
      rw [dif_neg (mem_sdiff.mp v.2).2]
    rw [h1, h2]
    ring
  rw [hlap_z, hsum_part]
  ring

private lemma one_edge_cross_bound {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (A : Finset (Fin n)) (r : ℕ) (hr : 1 ≤ r) (f : Sect A r → ℝ)
    {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) (hij : i < j)
    (hmax_all : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → zNormDef hr f a b ≤ zNormDef hr f i j)
    (v : Fin n) (hvA' : v ∈ (A.erase i).erase j) :
    ∑ S' : Sect ((A.erase i).erase j) (r - 1),
      zFunDef hr f i j hi hj hij.ne S' * crossTerm w A r hr f hi hj hij.ne v hvA' S' ≤
    (ws w i v + ws w j v) * zNormDef hr f i j := by
  classical
  set A' := (A.erase i).erase j with hA'_def
  let z : Sect A' (r - 1) → ℝ := zFunDef hr f i j hi hj hij.ne
  have hz_norm : ∑ S' : Sect A' (r - 1), (z S') ^ 2 = zNormDef hr f i j := by
    dsimp only [zNormDef]; rw [dif_pos ⟨hi, hj, hij.ne⟩]
  have hvj : v ≠ j := (mem_erase.mp hvA').1
  have hvi : v ≠ i := (mem_erase.mp (mem_erase.mp hvA').2).1
  have hvA : v ∈ A := mem_of_mem_erase (mem_of_mem_erase hvA')
  let gi : Sect A' (r - 1) → ℝ := fun S' =>
    if hvS : v ∈ S'.1 then
      -(f (addElemSect hr j hj (notMem_erase j (A.erase i))
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S') -
        f (ins2Sect hr hi hj hij.ne S' v hvS))
    else
      f (addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S') -
      f (ins1Sect hr S' v hvA' hvS)
  let gj : Sect A' (r - 1) → ℝ := fun S' =>
    if hvS : v ∈ S'.1 then
      f (addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S') -
      f (ins2Sect hr hi hj hij.ne S' v hvS)
    else
      -(f (addElemSect hr j hj (notMem_erase j (A.erase i))
          (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S') -
        f (ins1Sect hr S' v hvA' hvS))
  have hsplit_v : (∑ S' : Sect A' (r - 1), z S' * crossTerm w A r hr f hi hj hij.ne v hvA' S') =
      ws w i v * (∑ S' : Sect A' (r - 1), z S' * gi S') +
      ws w j v * (∑ S' : Sect A' (r - 1), z S' * gj S') := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S' _ => ?_
    dsimp only [crossTerm, gi, gj]
    split_ifs
    · rw [ws_symm w v j, ws_symm w v i]; ring
    · ring
  rw [hsplit_v]
  have hgi_norm : ∑ S' : Sect A' (r - 1), (gi S') ^ 2 = zNormDef hr f i v := by
    dsimp only [zNormDef]
    rw [dif_pos ⟨hi, hvA, hvi.symm⟩]
    let mapI : Sect A' (r - 1) → Sect ((A.erase i).erase v) (r - 1) := fun S' =>
      if hvS : v ∈ S'.1 then
        ⟨insert j (S'.1.erase v), ⟨fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_erase.mpr ⟨hvj.symm, mem_erase.mpr ⟨hij.ne.symm, hj⟩⟩
          · have hxA' := S'.2.1 (mem_of_mem_erase hx')
            exact mem_erase.mpr ⟨(mem_erase.mp hx').1, (mem_erase.mp hxA').2⟩,
          by
            have hj' : j ∉ S'.1.erase v := fun hm => notMem_erase j (A.erase i) (S'.2.1 (mem_of_mem_erase hm))
            rw [card_insert_of_notMem hj', card_erase_of_mem hvS, S'.2.2]
            have hpos' : 0 < S'.1.card := card_pos.mpr ⟨v, hvS⟩
            omega⟩⟩
      else
        ⟨S'.1, ⟨fun x hx => by
          have hxA' := S'.2.1 hx
          exact mem_erase.mpr ⟨fun h => hvS (h ▸ hx), (mem_erase.mp hxA').2⟩, S'.2.2⟩⟩
    refine sum_nbij mapI (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro S1 _ S2 _ h
      apply Subtype.ext
      dsimp only [mapI] at h
      by_cases h1 : v ∈ S1.1 <;> by_cases h2 : v ∈ S2.1
      · rw [dif_pos h1, dif_pos h2] at h
        have heq : insert j (S1.1.erase v) = insert j (S2.1.erase v) := congrArg Subtype.val h
        have hj1 : j ∉ S1.1.erase v := fun hm => notMem_erase j (A.erase i) (S1.2.1 (mem_of_mem_erase hm))
        have hj2 : j ∉ S2.1.erase v := fun hm => notMem_erase j (A.erase i) (S2.2.1 (mem_of_mem_erase hm))
        have heq2 : S1.1.erase v = S2.1.erase v := by
          rw [← erase_insert hj1, heq, erase_insert hj2]
        rw [← insert_erase h1, heq2, insert_erase h2]
      · rw [dif_pos h1, dif_neg h2] at h
        have : j ∈ S2.1 := by
          have heq := congrArg Subtype.val h
          rw [← heq]; exact mem_insert_self j _
        exact (notMem_erase j (A.erase i) (S2.2.1 this)).elim
      · rw [dif_neg h1, dif_pos h2] at h
        have : j ∈ S1.1 := by
          have heq := congrArg Subtype.val h
          rw [heq]; exact mem_insert_self j _
        exact (notMem_erase j (A.erase i) (S1.2.1 this)).elim
      · rw [dif_neg h1, dif_neg h2] at h
        exact congrArg (Subtype.val : Sect ((A.erase i).erase v) (r - 1) → Finset (Fin n)) h
    · intro T _
      by_cases hjT : j ∈ T.1
      · let S' : Sect A' (r - 1) := ⟨insert v (T.1.erase j), ⟨fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hvA'
          · have hxT := T.2.1 (mem_of_mem_erase hx')
            exact mem_erase.mpr ⟨(mem_erase.mp hx').1, (mem_erase.mp hxT).2⟩,
          by
            have hv' : v ∉ T.1.erase j := fun hm => notMem_erase v (A.erase i) (T.2.1 (mem_of_mem_erase hm))
            rw [card_insert_of_notMem hv', card_erase_of_mem hjT, T.2.2]
            have hpos' : 0 < T.1.card := card_pos.mpr ⟨j, hjT⟩
            omega⟩⟩
        refine ⟨S', Finset.mem_coe.mpr (mem_univ _), ?_⟩
        apply Subtype.ext
        dsimp only [mapI]
        rw [dif_pos (mem_insert_self v _)]
        change insert j ((insert v (T.1.erase j)).erase v) = T.1
        have hv' : v ∉ T.1.erase j := fun hm => notMem_erase v (A.erase i) (T.2.1 (mem_of_mem_erase hm))
        rw [erase_insert hv', insert_erase hjT]
      · let S' : Sect A' (r - 1) := ⟨T.1, ⟨fun x hx => by
          have hxT := T.2.1 hx
          exact mem_erase.mpr ⟨fun h => hjT (h ▸ hx), (mem_erase.mp hxT).2⟩, T.2.2⟩⟩
        refine ⟨S', Finset.mem_coe.mpr (mem_univ _), ?_⟩
        apply Subtype.ext
        dsimp only [mapI]
        have hv' : v ∉ S'.1 := fun hm => notMem_erase v (A.erase i) (T.2.1 hm)
        rw [dif_neg hv']
    · intro S' _
      dsimp only [gi, zFunDef]
      by_cases hvS : v ∈ S'.1
      · rw [dif_pos hvS]
        have hmap : (mapI S').1 = insert j (S'.1.erase v) := by
          dsimp only [mapI]; rw [dif_pos hvS]
        have h1 : addElemSect hr j hj (notMem_erase j (A.erase i))
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' =
            addElemSect hr v hvA (notMem_erase v (A.erase i))
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapI S') := by
          apply Subtype.ext
          change insert j S'.1 = insert v (mapI S').1
          rw [hmap, insert_comm, insert_erase hvS]
        have h2 : ins2Sect hr hi hj hij.ne S' v hvS =
            addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapI S') := by
          apply Subtype.ext
          change insert i (insert j (S'.1.erase v)) = insert i (mapI S').1
          rw [hmap]
        rw [h1, h2]
        ring
      · rw [dif_neg hvS]
        have hmap : (mapI S').1 = S'.1 := by
          dsimp only [mapI]; rw [dif_neg hvS]
        have h1 : addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' =
            addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapI S') := by
          apply Subtype.ext
          change insert i S'.1 = insert i (mapI S').1
          rw [hmap]
        have h2 : ins1Sect hr S' v hvA' hvS =
            addElemSect hr v hvA (notMem_erase v (A.erase i))
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapI S') := by
          apply Subtype.ext
          change insert v S'.1 = insert v (mapI S').1
          rw [hmap]
        rw [h1, h2]
  have hgj_norm : ∑ S' : Sect A' (r - 1), (gj S') ^ 2 = zNormDef hr f j v := by
    dsimp only [zNormDef]
    rw [dif_pos ⟨hj, hvA, hvj.symm⟩]
    let mapJ : Sect A' (r - 1) → Sect ((A.erase j).erase v) (r - 1) := fun S' =>
      if hvS : v ∈ S'.1 then
        ⟨insert i (S'.1.erase v), ⟨fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_erase.mpr ⟨hvi.symm, mem_erase.mpr ⟨hij.ne, hi⟩⟩
          · have hxA' := S'.2.1 (mem_of_mem_erase hx')
            have hxj := (mem_erase.mp hxA').1
            have hxA := mem_of_mem_erase (mem_of_mem_erase hxA')
            exact mem_erase.mpr ⟨(mem_erase.mp hx').1, mem_erase.mpr ⟨hxj, hxA⟩⟩,
          by
            have hi' : i ∉ S'.1.erase v := fun hm =>
              (mem_erase.mp (mem_erase.mp (S'.2.1 (mem_of_mem_erase hm))).2).1 rfl
            rw [card_insert_of_notMem hi', card_erase_of_mem hvS, S'.2.2]
            have hpos' : 0 < S'.1.card := card_pos.mpr ⟨v, hvS⟩
            omega⟩⟩
      else
        ⟨S'.1, ⟨fun x hx => by
          have hxA' := S'.2.1 hx
          have hxj := (mem_erase.mp hxA').1
          have hxA := mem_of_mem_erase (mem_of_mem_erase hxA')
          exact mem_erase.mpr ⟨fun h => hvS (h ▸ hx), mem_erase.mpr ⟨hxj, hxA⟩⟩, S'.2.2⟩⟩
    refine sum_nbij mapJ (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro S1 _ S2 _ h
      apply Subtype.ext
      dsimp only [mapJ] at h
      by_cases h1 : v ∈ S1.1 <;> by_cases h2 : v ∈ S2.1
      · rw [dif_pos h1, dif_pos h2] at h
        have heq : insert i (S1.1.erase v) = insert i (S2.1.erase v) := congrArg Subtype.val h
        have hi1 : i ∉ S1.1.erase v := fun hm =>
          (mem_erase.mp (mem_erase.mp (S1.2.1 (mem_of_mem_erase hm))).2).1 rfl
        have hi2 : i ∉ S2.1.erase v := fun hm =>
          (mem_erase.mp (mem_erase.mp (S2.2.1 (mem_of_mem_erase hm))).2).1 rfl
        have heq2 : S1.1.erase v = S2.1.erase v := by
          rw [← erase_insert hi1, heq, erase_insert hi2]
        rw [← insert_erase h1, heq2, insert_erase h2]
      · rw [dif_pos h1, dif_neg h2] at h
        have : i ∈ S2.1 := by
          have heq := congrArg Subtype.val h
          rw [← heq]; exact mem_insert_self i _
        exact ((mem_erase.mp (mem_erase.mp (S2.2.1 this)).2).1 rfl).elim
      · rw [dif_neg h1, dif_pos h2] at h
        have : i ∈ S1.1 := by
          have heq := congrArg Subtype.val h
          rw [heq]; exact mem_insert_self i _
        exact ((mem_erase.mp (mem_erase.mp (S1.2.1 this)).2).1 rfl).elim
      · rw [dif_neg h1, dif_neg h2] at h
        exact congrArg (Subtype.val : Sect ((A.erase j).erase v) (r - 1) → Finset (Fin n)) h
    · intro T _
      by_cases hiT : i ∈ T.1
      · let S' : Sect A' (r - 1) := ⟨insert v (T.1.erase i), ⟨fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact hvA'
          · have hxT := T.2.1 (mem_of_mem_erase hx')
            have hxj := (mem_erase.mp (mem_erase.mp hxT).2).1
            have hxA := mem_of_mem_erase (mem_of_mem_erase hxT)
            exact mem_erase.mpr ⟨hxj, mem_erase.mpr ⟨(mem_erase.mp hx').1, hxA⟩⟩,
          by
            have hv' : v ∉ T.1.erase i := fun hm => notMem_erase v (A.erase j) (T.2.1 (mem_of_mem_erase hm))
            rw [card_insert_of_notMem hv', card_erase_of_mem hiT, T.2.2]
            have hpos' : 0 < T.1.card := card_pos.mpr ⟨i, hiT⟩
            omega⟩⟩
        refine ⟨S', Finset.mem_coe.mpr (mem_univ _), ?_⟩
        apply Subtype.ext
        dsimp only [mapJ]
        rw [dif_pos (mem_insert_self v _)]
        change insert i ((insert v (T.1.erase i)).erase v) = T.1
        have hv' : v ∉ T.1.erase i := fun hm => notMem_erase v (A.erase j) (T.2.1 (mem_of_mem_erase hm))
        rw [erase_insert hv', insert_erase hiT]
      · let S' : Sect A' (r - 1) := ⟨T.1, ⟨fun x hx => by
          have hxT := T.2.1 hx
          have hxj := (mem_erase.mp (mem_erase.mp hxT).2).1
          have hxA := mem_of_mem_erase (mem_of_mem_erase hxT)
          exact mem_erase.mpr ⟨hxj, mem_erase.mpr ⟨fun h => hiT (h ▸ hx), hxA⟩⟩, T.2.2⟩⟩
        refine ⟨S', Finset.mem_coe.mpr (mem_univ _), ?_⟩
        apply Subtype.ext
        dsimp only [mapJ]
        have hv' : v ∉ S'.1 := fun hm => notMem_erase v (A.erase j) (T.2.1 hm)
        rw [dif_neg hv']
    · intro S' _
      dsimp only [gj, zFunDef]
      by_cases hvS : v ∈ S'.1
      · rw [dif_pos hvS]
        have hmap : (mapJ S').1 = insert i (S'.1.erase v) := by
          dsimp only [mapJ]; rw [dif_pos hvS]
        have h1 : addElemSect hr i hi (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' =
            addElemSect hr v hvA (notMem_erase v (A.erase j))
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapJ S') := by
          apply Subtype.ext
          change insert i S'.1 = insert v (mapJ S').1
          rw [hmap, insert_comm, insert_erase hvS]
        have h2 : ins2Sect hr hi hj hij.ne S' v hvS =
            addElemSect hr j hj (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapJ S') := by
          apply Subtype.ext
          change insert i (insert j (S'.1.erase v)) = insert j (mapJ S').1
          rw [hmap, insert_comm]
        rw [h1, h2]
        ring
      · rw [dif_neg hvS]
        have hmap : (mapJ S').1 = S'.1 := by
          dsimp only [mapJ]; rw [dif_neg hvS]
        have h1 : addElemSect hr j hj (notMem_erase j (A.erase i))
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' =
            addElemSect hr j hj (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapJ S') := by
          apply Subtype.ext
          change insert j S'.1 = insert j (mapJ S').1
          rw [hmap]
        have h2 : ins1Sect hr S' v hvA' hvS =
            addElemSect hr v hvA (notMem_erase v (A.erase j))
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (mapJ S') := by
          apply Subtype.ext
          change insert v S'.1 = insert v (mapJ S').1
          rw [hmap]
        rw [h1, h2]
        ring
  have hcs_i : ∑ S' : Sect A' (r - 1), z S' * gi S' ≤ zNormDef hr f i j := by
    have hsq : 0 ≤ ∑ S' : Sect A' (r - 1), (z S' - gi S') ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ S' : Sect A' (r - 1), (z S' - gi S') ^ 2 =
        (∑ S' : Sect A' (r - 1), (z S') ^ 2) - 2 * (∑ S' : Sect A' (r - 1), z S' * gi S') +
        ∑ S' : Sect A' (r - 1), (gi S') ^ 2 := by
      have hpt : ∀ S' : Sect A' (r - 1), (z S' - gi S') ^ 2 =
          (z S') ^ 2 - 2 * (z S' * gi S') + (gi S') ^ 2 := fun _ => by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hle_iv := hmax_all i hi v hvA hvi.symm
    linarith
  have hcs_j : ∑ S' : Sect A' (r - 1), z S' * gj S' ≤ zNormDef hr f i j := by
    have hsq : 0 ≤ ∑ S' : Sect A' (r - 1), (z S' - gj S') ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ S' : Sect A' (r - 1), (z S' - gj S') ^ 2 =
        (∑ S' : Sect A' (r - 1), (z S') ^ 2) - 2 * (∑ S' : Sect A' (r - 1), z S' * gj S') +
        ∑ S' : Sect A' (r - 1), (gj S') ^ 2 := by
      have hpt : ∀ S' : Sect A' (r - 1), (z S' - gj S') ^ 2 =
          (z S') ^ 2 - 2 * (z S' * gj S') + (gj S') ^ 2 := fun _ => by ring
      simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hle_jv := hmax_all j hj v hvA hvj.symm
    linarith
  have h1 := mul_le_mul_of_nonneg_left hcs_i (ws_nonneg w hw i v)
  have h2 := mul_le_mul_of_nonneg_left hcs_j (ws_nonneg w hw j v)
  linarith

private lemma one_edge_step {n : ℕ} (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j)
    (A : Finset (Fin n)) (r : ℕ) (hr : 1 ≤ r) (hpos : 0 < muSec w A r) :
    ∃ i ∈ A, ∃ j ∈ A, i < j ∧
      muSec w A r ≤ muSec w ((A.erase i).erase j) (r - 1) +
        (2 * w i j + ∑ v ∈ (A.erase i).erase j, (ws w i v + ws w j v)) := by
  classical
  have hne_sect : Nonempty (Sect A r) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hset : ({0} ∪ {val | ∃ f : Sect A r → ℝ, ∑ S, (f S) ^ 2 = 1 ∧ val = tokEnergy w A r f}) = {0} := by
      ext val
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, or_iff_left_iff_imp]
      rintro ⟨f, hf1, rfl⟩
      simp at hf1
    unfold muSec at hpos
    rw [hset, csSup_singleton] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨L, hL⟩ := tokLap_linear w A r
  have hW_ne : ∃ v ∈ (⊤ : Submodule ℝ (Sect A r → ℝ)), v ≠ 0 := by
    obtain ⟨S0⟩ := hne_sect
    refine ⟨fun S => if S = S0 then 1 else 0, trivial, fun h => ?_⟩
    have := congrFun h S0
    simp at this
  obtain ⟨f, _, hf1, hfmax, hfeig⟩ := exists_max_eigenvector (⊤ : Submodule ℝ (Sect A r → ℝ)) L
    (fun _ _ => trivial) (fun u v => by simp_rw [hL]; exact tokLap_symm w A r u v) hW_ne
  set lam : ℝ := ∑ S, f S * L f S with hlam_def
  have hlam_eq : lam = muSec w A r := by
    apply le_antisymm
    · have : lam = tokEnergy w A r f := by unfold tokEnergy; simp_rw [← hL]; exact hlam_def
      rw [this]
      exact le_csSup (muSec_bddAbove w hw A r) (Or.inr ⟨f, hf1, rfl⟩)
    · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro val (rfl | ⟨g, hg1, rfl⟩)
      · have h0 := tokEnergy_nonneg w hw A r f
        unfold tokEnergy at h0
        simp_rw [← hL] at h0
        exact h0
      · have h := hfmax g trivial
        rw [hg1, mul_one] at h
        unfold tokEnergy
        simp_rw [← hL]
        exact h
  have hlam_pos : 0 < lam := by linarith
  have hlap_eq : ∀ S : Sect A r, tokLap w A r f S = lam * f S := fun S => by
    have := congrFun hfeig S
    rw [hL] at this
    simpa [Pi.smul_apply, smul_eq_mul] using this
  let addElem {B : Finset (Fin n)} := @addElemSect n A B r hr
  let zFun := zFunDef hr f
  let zNorm := zNormDef hr f
  have hzNorm_symm : ∀ a b, zNorm a b = zNorm b a := by
    intro a b
    dsimp only [zNorm, zNormDef]
    by_cases h : a ∈ A ∧ b ∈ A ∧ a ≠ b
    · have h' : b ∈ A ∧ a ∈ A ∧ b ≠ a := ⟨h.2.1, h.1, h.2.2.symm⟩
      rw [dif_pos h, dif_pos h']
      have hB : (A.erase a).erase b = (A.erase b).erase a := Finset.erase_right_comm
      let eB : Sect ((A.erase a).erase b) (r - 1) ≃ Sect ((A.erase b).erase a) (r - 1) :=
        Equiv.subtypeEquivRight fun S => by rw [hB]
      rw [← Equiv.sum_comp eB]
      refine sum_congr rfl fun S' _ => ?_
      have heq : zFunDef hr f b a h'.1 h'.2.1 h'.2.2 (eB S') = - zFunDef hr f a b h.1 h.2.1 h.2.2 S' := by
        unfold zFunDef
        have h1 : addElemSect hr b h'.1 (fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl)
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (eB S') =
            addElemSect hr b h.2.1 (notMem_erase b (A.erase a))
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' := Subtype.ext rfl
        have h2 : addElemSect hr a h'.2.1 (notMem_erase a (A.erase b))
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) (eB S') =
            addElemSect hr a h.1 (fun hm => (mem_erase.mp (mem_erase.mp hm).2).1 rfl)
              (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' := Subtype.ext rfl
        rw [h1, h2]
        ring
      rw [heq, neg_sq]
    · have h' : ¬ (b ∈ A ∧ a ∈ A ∧ b ≠ a) := fun hc => h ⟨hc.2.1, hc.1, hc.2.2.symm⟩
      rw [dif_neg h, dif_neg h']
  let pairs : Finset (Fin n × Fin n) := (A ×ˢ A).filter (fun p => p.1 < p.2)
  have hpairs_ne : pairs.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hE0 : tokEnergy w A r f = 0 := by
      unfold tokEnergy
      rw [tokLap_symm_and_energy]
      refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
      split_ifs with huv
      · exfalso
        have : (u, v) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv⟩
        rw [hempty] at this
        exact notMem_empty _ this
      · rfl
    have : lam = 0 := by unfold tokEnergy at hE0; simp_rw [← hL] at hE0; exact hE0
    linarith
  obtain ⟨⟨i, j⟩, hij_mem, hij_max⟩ := pairs.exists_max_image (fun p => zNorm p.1 p.2) hpairs_ne
  have hi : i ∈ A := (mem_product.mp (mem_filter.mp hij_mem).1).1
  have hj : j ∈ A := (mem_product.mp (mem_filter.mp hij_mem).1).2
  have hij : i < j := (mem_filter.mp hij_mem).2
  have hmax_all : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → zNorm a b ≤ zNorm i j := by
    intro a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hij_max (a, b) (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hlt⟩)
    · rw [hzNorm_symm a b]
      exact hij_max (b, a) (mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hgt⟩)
  have hzNorm_pos : 0 < zNorm i j := by
    have hE_eq : lam = ∑ u ∈ A, ∑ v ∈ A, if u < v then w u v * zNorm u v else 0 := by
      have h1 : lam = tokEnergy w A r f := by unfold tokEnergy; simp_rw [← hL]; exact hlam_def
      rw [h1]
      unfold tokEnergy
      rw [tokLap_symm_and_energy]
      refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
      split_ifs with huv
      · congr 1
        dsimp only [zNorm, zNormDef]
        rw [dif_pos ⟨hu, hv, huv.ne⟩]
        let toSub : Sect ((A.erase u).erase v) (r - 1) → Sect A r :=
          addElem u hu (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl)
            (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx))
        have hsq_eq : (∑ S : Sect A r, if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
              (f S - f (swapSect S u v h.1 h.2)) *
              (f S - f (swapSect S u v h.1 h.2)) else 0) =
            ∑ S ∈ univ.filter (fun S : Sect A r => u ∈ S.1 ∧ v ∈ A \ S.1),
              if h : u ∈ S.1 ∧ v ∈ A \ S.1 then
                (f S - f (swapSect S u v h.1 h.2)) ^ 2 else 0 := by
          rw [← sum_subset (filter_subset (fun S : Sect A r => u ∈ S.1 ∧ v ∈ A \ S.1) univ)]
          · refine sum_congr rfl fun S _ => ?_
            split_ifs
            · ring
            · rfl
          · intro S _ hS
            rw [dif_neg (by simpa using hS)]
        rw [hsq_eq]
        symm
        refine sum_nbij toSub ?_ ?_ ?_ ?_
        · intro S' _
          simp only [mem_filter, mem_univ, true_and, toSub, addElem, addElemSect, mem_insert, mem_sdiff]
          refine ⟨Or.inl trivial, hv, fun hv_mem => ?_⟩
          rcases hv_mem with rfl | hv'
          · exact huv.ne rfl
          · exact notMem_erase v (A.erase u) (S'.2.1 hv')
        · intro S1 _ S2 _ h
          apply Subtype.ext
          have h1 : insert u S1.1 = insert u S2.1 := congrArg Subtype.val h
          have hu1 : u ∉ S1.1 := fun hm => (mem_erase.mp (mem_erase.mp (S1.2.1 hm)).2).1 rfl
          have hu2 : u ∉ S2.1 := fun hm => (mem_erase.mp (mem_erase.mp (S2.2.1 hm)).2).1 rfl
          ext x
          have hx := congrArg (x ∈ ·) h1
          simp only [mem_insert] at hx
          by_cases hxu : x = u
          · subst hxu; simp [hu1, hu2]
          · simpa [hxu] using hx
        · intro S hS
          simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, mem_sdiff] at hS
          let S' : Sect ((A.erase u).erase v) (r - 1) :=
            ⟨S.1.erase u, ⟨fun x hx => by
              have hxS := mem_of_mem_erase hx
              have hxu := (mem_erase.mp hx).1
              have hxv : x ≠ v := fun h => hS.2.2 (h ▸ hxS)
              exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, S.2.1 hxS⟩⟩,
              by rw [card_erase_of_mem hS.1, S.2.2]⟩⟩
          refine ⟨S', Finset.mem_coe.mpr (mem_univ _), ?_⟩
          apply Subtype.ext
          exact insert_erase hS.1
        · intro S' _
          have hcond : u ∈ (toSub S').1 ∧ v ∈ A \ (toSub S').1 := by
            simp only [toSub, addElem, addElemSect, mem_insert, mem_sdiff]
            exact ⟨Or.inl trivial, hv, fun hm => by
              rcases hm with rfl | hm'
              · exact huv.ne rfl
              · exact notMem_erase v (A.erase u) (S'.2.1 hm')⟩
          rw [dif_pos hcond]
          have hsw : swapSect (toSub S') u v hcond.1 hcond.2 =
              addElem v hv (notMem_erase v (A.erase u))
                (fun _ hx => mem_of_mem_erase (mem_of_mem_erase hx)) S' := by
            apply Subtype.ext
            change insert v ((insert u S'.1).erase u) = insert v S'.1
            have hu' : u ∉ S'.1 := fun hm => (mem_erase.mp (mem_erase.mp (S'.2.1 hm)).2).1 rfl
            rw [erase_insert hu']
          rw [hsw]
          rfl
      · rfl
    by_contra hle0
    have h0 : zNorm i j = 0 := by
      have hnn : 0 ≤ zNorm i j := by
        dsimp only [zNorm, zNormDef]; rw [dif_pos ⟨hi, hj, hij.ne⟩]
        exact sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hlam0 : lam ≤ 0 := by
      rw [hE_eq]
      refine sum_nonpos fun u hu => sum_nonpos fun v hv => ?_
      split_ifs with huv
      · have hle := hmax_all u hu v hv huv.ne
        rw [h0] at hle
        have hnn : 0 ≤ zNorm u v := by
          dsimp only [zNorm, zNormDef]; rw [dif_pos ⟨hu, hv, huv.ne⟩]
          exact sum_nonneg fun _ _ => sq_nonneg _
        have : zNorm u v = 0 := by linarith
        rw [this, mul_zero]
      · exact le_rfl
    linarith
  set A' := (A.erase i).erase j with hA'_def
  let z : Sect A' (r - 1) → ℝ := zFunDef hr f i j hi hj hij.ne
  have hz_norm : ∑ S' : Sect A' (r - 1), (z S') ^ 2 = zNormDef hr f i j := by
    dsimp only [zNormDef]
    rw [dif_pos ⟨hi, hj, hij.ne⟩]
  have hdiff : ∀ S' : Sect A' (r - 1),
      lam * z S' = tokLap w A' (r - 1) z S' + 2 * w i j * z S' +
        ∑ v ∈ A'.attach, crossTerm w A r hr f hi hj hij.ne v.1 v.2 S' :=
    fun S' => one_edge_diff_eq w A r hr f lam hlap_eq hi hj hij S'
  have hinner_eq : lam * zNormDef hr f i j =
      tokEnergy w A' (r - 1) z + 2 * w i j * zNormDef hr f i j +
      ∑ v ∈ A'.attach, ∑ S' : Sect A' (r - 1),
        z S' * crossTerm w A r hr f hi hj hij.ne v.1 v.2 S' := by
    rw [← hz_norm, mul_sum]
    have hpt : ∀ S' : Sect A' (r - 1), lam * (z S') ^ 2 = z S' * (lam * z S') := fun _ => by ring
    simp_rw [hpt, hdiff, mul_add, sum_add_distrib]
    have h3 : ∑ S' : Sect A' (r - 1),
          z S' * ∑ v ∈ A'.attach, crossTerm w A r hr f hi hj hij.ne v.1 v.2 S' =
        ∑ v ∈ A'.attach, ∑ S' : Sect A' (r - 1),
          z S' * crossTerm w A r hr f hi hj hij.ne v.1 v.2 S' := by
      simp_rw [mul_sum]; exact sum_comm
    have h2 : ∑ S' : Sect A' (r - 1), z S' * (2 * w i j * z S') = 2 * w i j * zNormDef hr f i j := by
      rw [← hz_norm, mul_sum]
      refine sum_congr rfl fun S' _ => by ring
    rw [h2, h3, hz_norm]
    rfl
  have hE_z : tokEnergy w A' (r - 1) z ≤ muSec w A' (r - 1) * zNormDef hr f i j := by
    rw [← hz_norm]
    exact tokEnergy_le_muSec w hw A' (r - 1) z
  have hsum_cross :
      (∑ v ∈ A'.attach, ∑ S' : Sect A' (r - 1),
        z S' * crossTerm w A r hr f hi hj hij.ne v.1 v.2 S') ≤
      (∑ v ∈ A', (ws w i v + ws w j v)) * zNormDef hr f i j := by
    rw [sum_mul, ← sum_attach A' (fun v => (ws w i v + ws w j v) * zNormDef hr f i j)]
    exact sum_le_sum fun v _ => one_edge_cross_bound w hw A r hr f hi hj hij hmax_all v.1 v.2
  have htot : lam * zNormDef hr f i j ≤
      (muSec w A' (r - 1) + (2 * w i j + ∑ v ∈ A', (ws w i v + ws w j v))) * zNormDef hr f i j := by
    linarith
  have hdiv : lam ≤ muSec w A' (r - 1) + (2 * w i j + ∑ v ∈ A', (ws w i v + ws w j v)) := by
    nlinarith
  exact ⟨i, hi, j, hj, hij, by linarith⟩

private lemma polytabloid_comp_perm {n : ℕ} {σ : Rows n} (T : Boxes σ ≃ Fin n)
    (π : Equiv.Perm (Fin n)) (tab : Tabloid n) :
    polytabloid T (tab ∘ π) = polytabloid (T.trans π) tab := by
  classical
  unfold polytabloid
  dsimp only
  let conj : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun g => π * g * π⁻¹
      invFun := fun g => π⁻¹ * g * π
      left_inv := fun g => by group
      right_inv := fun g => by group }
  refine Finset.sum_nbij conj ?_ ?_ ?_ ?_
  · intro g hg
    simp only [mem_filter, mem_univ, true_and] at hg ⊢
    intro i
    change ((T.trans π).symm ((π * g * π⁻¹) i)).val.2 = ((T.trans π).symm i).val.2
    have h1 : (T.trans π).symm ((π * g * π⁻¹) i) = T.symm (g (π.symm i)) := by
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have h2 : (T.trans π).symm i = T.symm (π.symm i) := by
      simp
    rw [h1, h2]
    exact hg (π.symm i)
  · intro g₁ _ g₂ _ h
    exact conj.injective h
  · intro g' hg'
    refine ⟨conj.symm g', ?_, conj.apply_symm_apply g'⟩
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hg' ⊢
    intro i
    have h := hg' (π i)
    have h1 : (T.trans π).symm (g' (π i)) = T.symm ((conj.symm g') i) := by
      simp [conj, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have h2 : (T.trans π).symm (π i) = T.symm i := by
      simp
    rw [h1, h2] at h
    exact h
  · intro g _
    have hsign : Equiv.Perm.sign (conj g) = Equiv.Perm.sign g := by
      change Equiv.Perm.sign (π * g * π⁻¹) = Equiv.Perm.sign g
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    have harg : ∀ i, (T.trans π).symm ((conj g).symm i) = T.symm (g.symm (π.symm i)) := by
      intro i
      change (T.trans π).symm ((π * g * π⁻¹)⁻¹ i) = T.symm (g⁻¹ (π⁻¹ i))
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    have hiff : (tab ∘ π = fun i => (T.symm (g.symm i)).val.1) ↔
        (tab = fun i => ((T.trans π).symm ((conj g).symm i)).val.1) := by
      constructor
      · intro h
        funext i
        rw [harg i]
        have h' := congrFun h (π.symm i)
        simpa [Function.comp_apply] using h'
      · intro h
        funext i
        have h' := congrFun h (π i)
        simp only [Function.comp_apply]
        rw [h', harg (π i), Equiv.symm_apply_apply]
    rw [hsign]
    by_cases hc : tab ∘ π = fun i => (T.symm (g.symm i)).val.1
    · rw [if_pos hc, if_pos (hiff.mp hc)]
    · rw [if_neg hc, if_neg (mt hiff.mpr hc)]

private lemma polytabloid_col_perm {n : ℕ} {σ : Rows n} (T : Boxes σ ≃ Fin n)
    (g : Equiv.Perm (Fin n)) (hg : ∀ i, (T.symm (g i)).val.2 = (T.symm i).val.2)
    (tab : Tabloid n) :
    polytabloid (T.trans g) tab =
      (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * polytabloid T tab := by
  classical
  rw [← polytabloid_comp_perm]
  unfold polytabloid
  dsimp only
  rw [mul_sum]
  refine Finset.sum_nbij (fun h => g * h) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    intro i
    change (T.symm (g (h i))).val.2 = (T.symm i).val.2
    rw [hg (h i), hh i]
  · intro h1 _ h2 _ heq
    exact mul_left_cancel heq
  · intro h' hh'
    refine ⟨g⁻¹ * h', ?_, by group⟩
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hh' ⊢
    intro i
    have h1 := hg (g.symm (h' i))
    simp only [Equiv.apply_symm_apply] at h1
    change (T.symm (g.symm (h' i))).val.2 = (T.symm i).val.2
    rw [← h1, hh' i]
  · intro h _
    have harg : ∀ i, (g * h).symm i = h.symm (g.symm i) := by
      intro i
      change (g * h)⁻¹ i = h⁻¹ (g⁻¹ i)
      rw [mul_inv_rev]; rfl
    have hiff : (tab ∘ g = fun i => (T.symm (h.symm i)).val.1) ↔
        (tab = fun i => (T.symm ((g * h).symm i)).val.1) := by
      constructor
      · intro heq
        funext i
        rw [harg i]
        have h' := congrFun heq (g.symm i)
        simpa [Function.comp_apply] using h'
      · intro heq
        funext i
        have h' := congrFun heq (g i)
        simp only [Function.comp_apply]
        rw [h', harg (g i), Equiv.symm_apply_apply]
    by_cases hc : tab ∘ g = fun i => (T.symm (h.symm i)).val.1
    · rw [if_pos hc, if_pos (hiff.mp hc)]
      simp only [map_mul, Units.val_mul, Int.cast_mul]
      have hg2 : ((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs <;> simp [hs]
      calc (((Equiv.Perm.sign h : ℤˣ) : ℤ) : ℝ)
          = 1 * (((Equiv.Perm.sign h : ℤˣ) : ℤ) : ℝ) := (one_mul _).symm
        _ = ((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)) *
            (((Equiv.Perm.sign h : ℤˣ) : ℤ) : ℝ) := by rw [hg2]
        _ = _ := by ring
    · rw [if_neg hc, if_neg (mt hiff.mpr hc), mul_zero]

private lemma specht_lower_bound {n : ℕ} (τ : Rows n) (hτ : isPartition τ) (h2 : ∀ i, τ i ≤ 2)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, i < j → 0 ≤ w i j) :
    let r := (univ.filter (fun i : Fin n => 0 < τ i)).card
    let W := ∑ i : Fin n, ∑ j : Fin n, if i < j then w i j else 0
    2 * W - mu w univ (n - r) ≤ minEigenvalue τ w := by
  classical
  dsimp only
  set r := (univ.filter (fun i : Fin n => 0 < τ i)).card with hr_def
  set k := n - r with hk_def
  set W := ∑ i : Fin n, ∑ j : Fin n, if i < j then w i j else 0 with hW_def
  have hcol1_card : Fintype.card {b : Boxes τ // b.1.2.val = 1} = k := by
    have hcard_box : Fintype.card (Boxes τ) = n := by
      have hle : ∀ i : Fin n, τ i ≤ n := fun i => by
        have h1 := single_le_sum (fun j _ => Nat.zero_le (τ j)) (mem_univ i)
        have h2 := hτ.2
        omega
      let e : Boxes τ ≃ Σ i : Fin n, Fin (τ i) :=
        { toFun := fun b => ⟨b.1.1, ⟨b.1.2.val, b.2⟩⟩
          invFun := fun p => ⟨(p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hle p.1)⟩), p.2.isLt⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      simp [hτ.2]
    have hcol0_card : Fintype.card {b : Boxes τ // b.1.2.val = 0} = r := by
      let e0 : {b : Boxes τ // b.1.2.val = 0} ≃ {i : Fin n // 0 < τ i} :=
        { toFun := fun b => ⟨b.1.1.1, by have := b.1.2; omega⟩
          invFun := fun i => ⟨⟨(i.1, ⟨0, by have := i.1.isLt; omega⟩), i.2⟩, rfl⟩
          left_inv := fun ⟨⟨⟨i, c⟩, hb⟩, hc⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · rfl
            · exact Fin.ext hc.symm
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.card_congr e0, Fintype.card_subtype]
    have hpart : Fintype.card {b : Boxes τ // b.1.2.val = 0} +
        Fintype.card {b : Boxes τ // b.1.2.val = 1} = Fintype.card (Boxes τ) := by
      rw [Fintype.card_subtype, Fintype.card_subtype, ← card_union_of_disjoint]
      · congr 1
        ext b
        simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        have := b.2
        have := h2 b.1.1
        omega
      · rw [disjoint_left]
        intro b h0 h1
        simp only [mem_filter, mem_univ, true_and] at h0 h1
        omega
    omega
  have hex_T0 : Nonempty (Boxes τ ≃ Fin n) := by
    have hle : ∀ i : Fin n, τ i ≤ n := fun i => by
      have h1 := single_le_sum (fun j _ => Nat.zero_le (τ j)) (mem_univ i)
      have h2 := hτ.2
      omega
    let e : Boxes τ ≃ Σ i : Fin n, Fin (τ i) :=
      { toFun := fun b => ⟨b.1.1, ⟨b.1.2.val, b.2⟩⟩
        invFun := fun p => ⟨(p.1, ⟨p.2.val, lt_of_lt_of_le p.2.isLt (hle p.1)⟩), p.2.isLt⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
    have hc : Fintype.card (Boxes τ) = Fintype.card (Fin n) := by
      rw [Fintype.card_congr e, Fintype.card_sigma, Fintype.card_fin]
      simp [hτ.2]
    exact ⟨Fintype.equivOfCardEq hc⟩
  obtain ⟨T0⟩ := hex_T0
  have hex_TS : ∀ S : Sect (univ : Finset (Fin n)) k,
      ∃ T : Boxes τ ≃ Fin n, ∀ v : Fin n, (T.symm v).1.2.val = 1 ↔ v ∈ S.1 := by
    intro S
    have hc1 : Fintype.card {b : Boxes τ // b.1.2.val = 1} = Fintype.card {v : Fin n // v ∈ S.1} := by
      rw [hcol1_card, Fintype.card_coe, S.2.2]
    have hc0 : Fintype.card {b : Boxes τ // b.1.2.val ≠ 1} = Fintype.card {v : Fin n // v ∉ S.1} := by
      simp only [Fintype.card_subtype_compl, hcol1_card, Fintype.card_coe, S.2.2]
      have hcard_box : Fintype.card (Boxes τ) = Fintype.card (Fin n) := Fintype.card_congr T0
      rw [hcard_box]
    let e1 : {b : Boxes τ // b.1.2.val = 1} ≃ {v : Fin n // v ∈ S.1} := Fintype.equivOfCardEq hc1
    let e0 : {b : Boxes τ // b.1.2.val ≠ 1} ≃ {v : Fin n // v ∉ S.1} := Fintype.equivOfCardEq hc0
    let T : Boxes τ ≃ Fin n :=
      (Equiv.sumCompl (fun b : Boxes τ => b.1.2.val = 1)).symm.trans
        ((Equiv.sumCongr e1 e0).trans (Equiv.sumCompl (fun v : Fin n => v ∈ S.1)))
    refine ⟨T, fun v => ?_⟩
    constructor
    · intro h1
      have hmem : T (T.symm v) ∈ S.1 := by
        have hsum : (Equiv.sumCompl (fun b : Boxes τ => b.1.2.val = 1)).symm (T.symm v) =
            Sum.inl ⟨T.symm v, h1⟩ := by
          apply (Equiv.sumCompl _).injective
          rw [Equiv.apply_symm_apply]; rfl
        change (Equiv.sumCompl (fun v : Fin n => v ∈ S.1))
          ((Equiv.sumCongr e1 e0)
            ((Equiv.sumCompl (fun b : Boxes τ => b.1.2.val = 1)).symm (T.symm v))) ∈ S.1
        rw [hsum]
        exact (e1 ⟨T.symm v, h1⟩).2
      simpa using hmem
    · intro hv
      by_contra hne
      have hnot : T (T.symm v) ∉ S.1 := by
        have hsum : (Equiv.sumCompl (fun b : Boxes τ => b.1.2.val = 1)).symm (T.symm v) =
            Sum.inr ⟨T.symm v, hne⟩ := by
          apply (Equiv.sumCompl _).injective
          rw [Equiv.apply_symm_apply]; rfl
        change (Equiv.sumCompl (fun v : Fin n => v ∈ S.1))
          ((Equiv.sumCongr e1 e0)
            ((Equiv.sumCompl (fun b : Boxes τ => b.1.2.val = 1)).symm (T.symm v))) ∉ S.1
        rw [hsum]
        exact (e0 ⟨T.symm v, hne⟩).2
      exact hnot (by simpa using hv)
  let TS (S : Sect (univ : Finset (Fin n)) k) : Boxes τ ≃ Fin n := (hex_TS S).choose
  have hTS_spec (S : Sect (univ : Finset (Fin n)) k) :
      ∀ v : Fin n, ((TS S).symm v).1.2.val = 1 ↔ v ∈ S.1 := (hex_TS S).choose_spec
  let sgnT (T : Boxes τ ≃ Fin n) : ℝ := (((Equiv.Perm.sign (T0.symm.trans T) : ℤˣ) : ℤ) : ℝ)
  let Phi (x : Tabloid n → ℝ) (S : Sect (univ : Finset (Fin n)) k) : ℝ :=
    sgnT (TS S) * ∑ tab : Tabloid n, polytabloid (TS S) tab * x tab
  have hPhi_swap : ∀ (x : Tabloid n → ℝ) (u v : Fin n), u ≠ v →
      ∀ S : Sect (univ : Finset (Fin n)) k,
        Phi (fun tab => x (tab ∘ Equiv.swap u v)) S =
        - Phi x ⟨S.1.image (Equiv.swap u v),
          ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩ := by
    intro x u v huv S
    let σ := Equiv.swap u v
    let S' : Sect (univ : Finset (Fin n)) k :=
      ⟨S.1.image σ, ⟨subset_univ _, by rw [card_image_of_injective _ σ.injective, S.2.2]⟩⟩
    dsimp only [Phi]
    have hsum_eq : ∑ tab : Tabloid n, polytabloid (TS S) tab * x (tab ∘ σ) =
        ∑ tab : Tabloid n, polytabloid ((TS S).trans σ) tab * x tab := by
      let eSwap : Tabloid n ≃ Tabloid n := Equiv.arrowCongr σ (Equiv.refl (Fin n))
      rw [← Equiv.sum_comp eSwap]
      refine sum_congr rfl fun tab _ => ?_
      have hcomp : (tab ∘ σ) ∘ σ = tab := by funext a; simp [σ]
      change polytabloid (TS S) (tab ∘ σ) * x ((tab ∘ σ) ∘ σ) = _
      rw [hcomp, polytabloid_comp_perm]
    rw [hsum_eq]
    let g : Equiv.Perm (Fin n) := (TS S').symm.trans ((TS S).trans σ)
    have hcomp_T : (TS S').trans g = (TS S).trans σ := by
      ext b; simp [g]
    have hg_col : ∀ a : Fin n, ((TS S').symm (g a)).1.2 = ((TS S').symm a).1.2 := by
      intro a
      apply Fin.ext
      have ha1 : ((TS S').symm (g a)).1.2.val = 1 ↔ ((TS S').symm a).1.2.val = 1 := by
        rw [hTS_spec S' (g a)]
        have hga2 : g a = σ ((TS S) ((TS S').symm a)) := rfl
        rw [hga2]
        have hmem_iff : σ ((TS S) ((TS S').symm a)) ∈ S'.1 ↔ (TS S) ((TS S').symm a) ∈ S.1 := by
          simp only [S', mem_image]
          exact ⟨fun ⟨y, hyS, hy⟩ => σ.injective hy ▸ hyS, fun h => ⟨_, h, rfl⟩⟩
        rw [hmem_iff, ← hTS_spec S, Equiv.symm_apply_apply]
      have h1 := ((TS S').symm (g a)).2
      have h2' := ((TS S').symm a).2
      have h3 := h2 ((TS S').symm (g a)).1.1
      have h4 := h2 ((TS S').symm a).1.1
      omega
    have hpoly_eq : polytabloid ((TS S).trans σ) =
        fun tab => (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * polytabloid (TS S') tab := by
      funext tab
      rw [← hcomp_T, polytabloid_col_perm (TS S') g hg_col tab]
    have hperm_eq : σ * (T0.symm.trans (TS S)) = g * (T0.symm.trans (TS S')) := by
      exact Equiv.Perm.ext fun v => by
        change σ ((TS S) (T0.symm v)) = g ((TS S') (T0.symm v))
        have := congrArg (fun e : Boxes τ ≃ Fin n => e (T0.symm v)) hcomp_T
        exact this.symm
    have hsgn_eq : sgnT (TS S) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) = - sgnT (TS S') := by
      have hs := congrArg Equiv.Perm.sign hperm_eq
      simp only [map_mul, σ, Equiv.Perm.sign_swap huv] at hs
      have hsr : (-1 : ℝ) * sgnT (TS S) = (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * sgnT (TS S') := by
        dsimp only [sgnT]
        have hsz : (-1 : ℤ) * (Equiv.Perm.sign (T0.symm.trans (TS S)) : ℤ) =
            (Equiv.Perm.sign g : ℤ) * (Equiv.Perm.sign (T0.symm.trans (TS S')) : ℤ) := by
          have := congrArg (Units.val : ℤˣ → ℤ) hs
          simpa only [Units.val_mul, Units.val_neg, Units.val_one] using this
        exact_mod_cast hsz
      have hg2 : ((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]
      calc sgnT (TS S) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)
          = -((-1 * sgnT (TS S)) * (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)) := by ring
        _ = -(((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * sgnT (TS S')) *
              (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ)) := by rw [hsr]
        _ = -(sgnT (TS S') * ((((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) *
              (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ))) := by ring
        _ = -sgnT (TS S') := by rw [hg2]; ring
    simp_rw [hpoly_eq]
    have hpull : ∑ tab : Tabloid n, (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * polytabloid (TS S') tab * x tab =
        (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * ∑ tab : Tabloid n, polytabloid (TS S') tab * x tab := by
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    rw [hpull, ← mul_assoc, hsgn_eq]
    ring
  have hPhi_inj : ∀ x ∈ specht τ, Phi x = 0 → x = 0 := by
    intro x hx hPhi0
    have hTS_orth : ∀ S : Sect (univ : Finset (Fin n)) k,
        ∑ tab : Tabloid n, polytabloid (TS S) tab * x tab = 0 := by
      intro S
      have h0 := congrFun hPhi0 S
      dsimp only [Phi] at h0
      have hsne : sgnT (TS S) ≠ 0 := by
        dsimp only [sgnT]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (T0.symm.trans (TS S))) with h | h <;> simp [h]
      exact (mul_eq_zero.mp h0).resolve_left hsne
    have hT_orth : ∀ T : Boxes τ ≃ Fin n, ∑ tab : Tabloid n, polytabloid T tab * x tab = 0 := by
      intro T
      let ST : Finset (Fin n) := univ.filter (fun v => (T.symm v).1.2.val = 1)
      have hST_card : ST.card = k := by
        have hbij : Fintype.card {b : Boxes τ // b.1.2.val = 1} = ST.card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun b => ⟨T b.1, mem_filter.mpr ⟨mem_univ _, by simpa using b.2⟩⟩
              invFun := fun v => ⟨T.symm v.1, (mem_filter.mp v.2).2⟩
              left_inv := fun b => by apply Subtype.ext; simp
              right_inv := fun v => by apply Subtype.ext; simp }
        omega
      let S : Sect (univ : Finset (Fin n)) k := ⟨ST, subset_univ _, hST_card⟩
      let g : Equiv.Perm (Fin n) := (TS S).symm.trans T
      have hcomp_T : (TS S).trans g = T := by ext b; simp [g]
      have hg_col : ∀ a : Fin n, ((TS S).symm (g a)).1.2 = ((TS S).symm a).1.2 := by
        intro a
        apply Fin.ext
        have ha1 : ((TS S).symm (g a)).1.2.val = 1 ↔ ((TS S).symm a).1.2.val = 1 := by
          rw [hTS_spec S (g a)]
          have hga : g a = T ((TS S).symm a) := rfl
          rw [hga]
          simp only [S, ST, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
        have h1 := ((TS S).symm (g a)).2
        have h2' := ((TS S).symm a).2
        have h3 := h2 ((TS S).symm (g a)).1.1
        have h4 := h2 ((TS S).symm a).1.1
        omega
      have hpoly : ∀ tab, polytabloid T tab =
          (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * polytabloid (TS S) tab := fun tab => by
        rw [← hcomp_T, polytabloid_col_perm (TS S) g hg_col tab]
      simp_rw [hpoly]
      have hpull : ∑ tab : Tabloid n, (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * polytabloid (TS S) tab * x tab =
          (((Equiv.Perm.sign g : ℤˣ) : ℤ) : ℝ) * ∑ tab : Tabloid n, polytabloid (TS S) tab * x tab := by
        rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
      rw [hpull, hTS_orth S, mul_zero]
    have hall : ∀ y ∈ specht τ, ∑ tab : Tabloid n, y tab * x tab = 0 := by
      intro y hy
      refine Submodule.span_induction (p := fun y _ => ∑ tab : Tabloid n, y tab * x tab = 0)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨T, rfl⟩; exact hT_orth T
      · simp
      · intro a b _ _ ha hb
        simp only [Pi.add_apply, add_mul, sum_add_distrib, ha, hb, add_zero]
      · intro c a _ ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ha, mul_zero]
    have hx2 : ∑ tab : Tabloid n, (x tab) ^ 2 = 0 := by
      have h := hall x hx
      simpa only [sq] using h
    funext tab
    exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg (x t)).mp hx2 tab (mem_univ tab))
  let Aop : (Tabloid n → ℝ) →ₗ[ℝ] (Tabloid n → ℝ) :=
    { toFun := fun x tab =>
        ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          w u v * (x tab + x (tab ∘ Equiv.swap u v))
      map_add' := fun x y => by
        funext tab
        simp only [Pi.add_apply]
        have h : ∀ u v : Fin n, w u v * (x tab + y tab + (x (tab ∘ Equiv.swap u v) + y (tab ∘ Equiv.swap u v))) =
            w u v * (x tab + x (tab ∘ Equiv.swap u v)) + w u v * (y tab + y (tab ∘ Equiv.swap u v)) :=
          fun _ _ => by ring
        simp_rw [h, sum_add_distrib]
      map_smul' := fun c x => by
        funext tab
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∀ u v : Fin n, w u v * (c * x tab + c * x (tab ∘ Equiv.swap u v)) =
            c * (w u v * (x tab + x (tab ∘ Equiv.swap u v))) := fun _ _ => by ring
        simp_rw [h, ← mul_sum] }
  have hAop_app : ∀ (x : Tabloid n → ℝ) (tab : Tabloid n),
      Aop x tab = ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
        w u v * (x tab + x (tab ∘ Equiv.swap u v)) := fun _ _ => rfl
  have hAop_inv : ∀ x ∈ specht τ, Aop x ∈ specht τ := by
    intro x hx
    have hcomp_in : ∀ (u v : Fin n), (fun tab => x (tab ∘ Equiv.swap u v)) ∈ specht τ := by
      intro u v
      refine Submodule.span_induction
        (p := fun y _ => (fun tab => y (tab ∘ Equiv.swap u v)) ∈ specht τ) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨T, rfl⟩
        have heq : (fun tab => polytabloid T (tab ∘ Equiv.swap u v)) =
            polytabloid (T.trans (Equiv.swap u v)) := funext fun tab => polytabloid_comp_perm T _ tab
        rw [heq]
        exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro c a _ ha; exact Submodule.smul_mem _ c ha
    have hfun : Aop x = ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
        w u v • (x + (fun tab => x (tab ∘ Equiv.swap u v))) := by
      funext tab
      simp [Aop, mul_add]
    rw [hfun]
    exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
      Submodule.smul_mem _ _ (Submodule.add_mem _ hx (hcomp_in u v))
  have hAop_symm : ∀ x y : Tabloid n → ℝ, ∑ tab, x tab * Aop y tab = ∑ tab, y tab * Aop x tab := by
    intro x y
    simp_rw [hAop_app, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have hpull : ∀ f g : Tabloid n → ℝ,
        ∑ tab : Tabloid n, f tab * (w u v * (g tab + g (tab ∘ Equiv.swap u v))) =
        w u v * ∑ tab : Tabloid n, f tab * (g tab + g (tab ∘ Equiv.swap u v)) := by
      intro f g
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    rw [hpull, hpull]
    congr 1
    let σ := Equiv.swap u v
    let eSwap : Tabloid n ≃ Tabloid n := Equiv.arrowCongr σ (Equiv.refl (Fin n))
    have h1 : ∑ tab : Tabloid n, x tab * y (tab ∘ σ) = ∑ tab : Tabloid n, y tab * x (tab ∘ σ) := by
      rw [← Equiv.sum_comp eSwap]
      refine sum_congr rfl fun tab _ => ?_
      have hc : (tab ∘ σ) ∘ σ = tab := by funext a; simp [σ]
      change x (tab ∘ σ) * y ((tab ∘ σ) ∘ σ) = y tab * x (tab ∘ σ)
      rw [hc, mul_comm]
    simp_rw [mul_add, sum_add_distrib]
    have h0 : ∑ tab : Tabloid n, x tab * y tab = ∑ tab : Tabloid n, y tab * x tab :=
      sum_congr rfl fun _ _ => mul_comm _ _
    linarith
  have hAop_energy : ∀ x : Tabloid n → ℝ,
      energy w x + ∑ tab, x tab * Aop x tab = 2 * W * ∑ tab, (x tab) ^ 2 := by
    intro x
    unfold energy
    simp_rw [hAop_app]
    have h1 : ∑ tab, x tab * ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          w u v * (x tab + x (tab ∘ Equiv.swap u v)) =
        ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          w u v * ∑ tab : Tabloid n, x tab * (x tab + x (tab ∘ Equiv.swap u v)) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      refine sum_congr rfl fun _ _ => by ring
    rw [h1, ← sum_add_distrib]
    have hW_eq : W = ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v), w u v := by
      dsimp only [W]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_filter]
    rw [hW_eq, mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_add_distrib, sum_mul, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← mul_add, ← sum_add_distrib]
    have hpt : ∀ tab : Tabloid n,
        x tab * (x tab - x (tab ∘ Equiv.swap u v)) + x tab * (x tab + x (tab ∘ Equiv.swap u v)) =
        2 * (x tab) ^ 2 := fun _ => by ring
    simp_rw [hpt, ← mul_sum]
    ring
  have hPhi_Aop : ∀ (x : Tabloid n → ℝ) (S : Sect (univ : Finset (Fin n)) k),
      Phi (Aop x) S = tokLap w univ k (Phi x) S := by
    intro x S
    have hPhi_lin_sum : Phi (Aop x) S =
        ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩) := by
      have h1 : Phi (Aop x) S = ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          w u v * (Phi x S + Phi (fun tab => x (tab ∘ Equiv.swap u v)) S) := by
        dsimp only [Phi]
        have hAop_app : ∀ tab, Aop x tab = ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
            w u v * (x tab + x (tab ∘ Equiv.swap u v)) := fun _ => rfl
        simp_rw [hAop_app]
        have hswap : ∑ tab : Tabloid n, polytabloid (TS S) tab *
              (∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
                w u v * (x tab + x (tab ∘ Equiv.swap u v))) =
            ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
              w u v * ((∑ tab, polytabloid (TS S) tab * x tab) +
                ∑ tab, polytabloid (TS S) tab * x (tab ∘ Equiv.swap u v)) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun _ _ => by ring
        rw [hswap, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun v _ => by ring
      rw [h1]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v hv => ?_
      rw [hPhi_swap x u v (mem_filter.mp hv).2.ne S]
      ring
    rw [hPhi_lin_sum]
    unfold tokLap
    have hR : ∑ u ∈ S.1.attach, ∑ v ∈ (univ \ S.1).attach,
          ws w u.1 v.1 * (Phi x S - Phi x (swapSect S u.1 v.1 u.2 v.2)) =
        ∑ u : Fin n, ∑ v : Fin n,
          if h : u ∈ S.1 ∧ v ∉ S.1 then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0 := by
      have h1 : ∑ u ∈ S.1.attach, ∑ v ∈ (univ \ S.1).attach,
            ws w u.1 v.1 * (Phi x S - Phi x (swapSect S u.1 v.1 u.2 v.2)) =
          ∑ u ∈ S.1.attach, ∑ v ∈ (univ \ S.1).attach,
            ws w u.1 v.1 * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u.1 v.1),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u.1 v.1).injective, S.2.2]⟩⟩) := by
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        have hsw : swapSect S u.1 v.1 u.2 v.2 = ⟨S.1.image (Equiv.swap u.1 v.1),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u.1 v.1).injective, S.2.2]⟩⟩ := by
          apply Subtype.ext; exact swapSect_eq_image S u.2 v.2
        rw [hsw]
      rw [h1]
      have h2 : ∀ u : Fin n,
          ∑ v ∈ (univ \ S.1).attach,
            ws w u v.1 * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v.1),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v.1).injective, S.2.2]⟩⟩) =
          ∑ v ∈ univ \ S.1,
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩) :=
        fun u => Finset.sum_attach (univ \ S.1) (fun v =>
          ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩))
      simp_rw [h2]
      rw [Finset.sum_attach S.1 (fun u =>
        ∑ v ∈ univ \ S.1,
          ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩))]
      rw [← sum_subset (subset_univ S.1)]
      · refine sum_congr rfl fun u hu => ?_
        rw [← sum_subset (subset_univ (univ \ S.1))]
        · refine sum_congr rfl fun v hv => ?_
          rw [dif_pos ⟨hu, (mem_sdiff.mp hv).2⟩]
        · intro v _ hvn
          have : ¬ (u ∈ S.1 ∧ v ∉ S.1) := fun h => hvn (mem_sdiff.mpr ⟨mem_univ v, h.2⟩)
          rw [dif_neg this]
      · intro u _ hun
        refine sum_eq_zero fun v _ => ?_
        have : ¬ (u ∈ S.1 ∧ v ∉ S.1) := fun h => hun h.1
        rw [dif_neg this]
    rw [hR]
    have hL2 : ∑ u : Fin n, ∑ v ∈ univ.filter (fun v => u < v),
          w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩) =
        ∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0 := by
      refine sum_congr rfl fun u _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with huv
      · rw [ws_of_lt w huv]
      · rfl
    rw [hL2]
    have hsplit_R : ∑ u : Fin n, ∑ v : Fin n,
          (if h : u ∈ S.1 ∧ v ∉ S.1 then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0) =
        (∑ u : Fin n, ∑ v : Fin n,
          if h : u < v ∧ u ∈ S.1 ∧ v ∉ S.1 then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0) +
        (∑ u : Fin n, ∑ v : Fin n,
          if h : v < u ∧ u ∈ S.1 ∧ v ∉ S.1 then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0) := by
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h : u ∈ S.1 ∧ v ∉ S.1
      · have huv_ne : u ≠ v := fun heq => h.2 (heq ▸ h.1)
        rcases lt_or_gt_of_ne huv_ne with hlt | hgt
        · rw [dif_pos h, dif_pos ⟨hlt, h⟩, dif_neg (fun hc => lt_asymm hlt hc.1), add_zero]
        · rw [dif_pos h, dif_neg (fun hc => lt_asymm hgt hc.1), dif_pos ⟨hgt, h⟩, zero_add]
      · rw [dif_neg h, dif_neg (fun hc => h hc.2), dif_neg (fun hc => h hc.2), add_zero]
    rw [hsplit_R]
    have hswap2 : (∑ u : Fin n, ∑ v : Fin n,
          if h : v < u ∧ u ∈ S.1 ∧ v ∉ S.1 then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0) =
        ∑ u : Fin n, ∑ v : Fin n,
          if h : u < v ∧ u ∉ S.1 ∧ v ∈ S.1 then
            ws w u v * (Phi x S - Phi x ⟨S.1.image (Equiv.swap u v),
              ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩)
          else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
      by_cases h : u < v ∧ u ∉ S.1 ∧ v ∈ S.1
      · rw [dif_pos ⟨h.1, h.2.2, h.2.1⟩, dif_pos h, ws_symm]
        congr 3
        apply Subtype.ext
        change S.1.image (Equiv.swap v u) = S.1.image (Equiv.swap u v)
        rw [Equiv.swap_comm]
      · rw [dif_neg (fun hc => h ⟨hc.1, hc.2.2, hc.2.1⟩), dif_neg h]
    rw [hswap2]
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases huv : u < v
    · rw [if_pos huv]
      by_cases hu : u ∈ S.1 <;> by_cases hv : v ∈ S.1
      · have himg : S.1.image (Equiv.swap u v) = S.1 := by
          ext a
          simp only [mem_image]
          constructor
          · rintro ⟨b, hb, rfl⟩
            by_cases h1 : b = u
            · subst h1; rwa [Equiv.swap_apply_left]
            · by_cases h2 : b = v
              · subst h2; rwa [Equiv.swap_apply_right]
              · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
          · intro ha
            refine ⟨Equiv.swap u v a, ?_, Equiv.swap_apply_self u v a⟩
            by_cases h1 : a = u
            · subst h1; rwa [Equiv.swap_apply_left]
            · by_cases h2 : a = v
              · subst h2; rwa [Equiv.swap_apply_right]
              · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hSeq : (⟨S.1.image (Equiv.swap u v),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩ :
            Sect (univ : Finset (Fin n)) k) = S :=
          Subtype.ext himg
        rw [hSeq, sub_self, mul_zero, dif_neg (by tauto), dif_neg (by tauto), add_zero]
      · rw [dif_pos ⟨huv, hu, hv⟩, dif_neg (by tauto), add_zero]
      · rw [dif_neg (by tauto), dif_pos ⟨huv, hu, hv⟩, zero_add]
      · have himg : S.1.image (Equiv.swap u v) = S.1 := by
          ext a
          simp only [mem_image]
          constructor
          · rintro ⟨b, hb, rfl⟩
            have h1 : b ≠ u := fun h => hu (h ▸ hb)
            have h2 : b ≠ v := fun h => hv (h ▸ hb)
            rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
          · intro ha
            have h1 : a ≠ u := fun h => hu (h ▸ ha)
            have h2 : a ≠ v := fun h => hv (h ▸ ha)
            exact ⟨a, ha, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
        have hSeq : (⟨S.1.image (Equiv.swap u v),
            ⟨subset_univ _, by rw [card_image_of_injective _ (Equiv.swap u v).injective, S.2.2]⟩⟩ :
            Sect (univ : Finset (Fin n)) k) = S :=
          Subtype.ext himg
        rw [hSeq, sub_self, mul_zero, dif_neg (by tauto), dif_neg (by tauto), add_zero]
    · rw [if_neg huv, dif_neg (fun hc => huv hc.1), dif_neg (fun hc => huv hc.1), add_zero]
  have hspecht_ne : ∃ x ∈ specht τ, x ≠ 0 := by
    refine ⟨polytabloid T0, Submodule.subset_span ⟨T0, rfl⟩, fun h0 => ?_⟩
    let tab0 : Tabloid n := fun i => (T0.symm i).1.1
    have hv : polytabloid T0 tab0 = 1 := by
      unfold polytabloid
      dsimp only
      rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
      · have h1 : tab0 = fun i => (T0.symm ((1 : Equiv.Perm (Fin n)).symm i)).1.1 := by
          funext i; rfl
        rw [if_pos h1]
        simp
      · intro g hg hg1
        simp only [mem_filter, mem_univ, true_and] at hg
        rw [if_neg]
        intro htab
        apply hg1
        exact Equiv.Perm.ext fun v => by
          apply T0.symm.injective
          apply Subtype.ext
          apply Prod.ext
          · have h := congrFun htab (g v)
            simpa [tab0] using h
          · exact hg v
      · intro h1
        exfalso
        exact h1 (mem_filter.mpr ⟨mem_univ _, fun _ => rfl⟩)
    have := congrFun h0 tab0
    rw [hv] at this
    norm_num at this
  obtain ⟨x0, hx0_mem, hx0_norm, hx0_max, hx0_eig⟩ :=
    exists_max_eigenvector (specht τ) Aop hAop_inv hAop_symm hspecht_ne
  set lam : ℝ := ∑ tab, x0 tab * Aop x0 tab with hlam_def
  have hx0_ne : x0 ≠ 0 := by
    intro h0; rw [h0] at hx0_norm; simp at hx0_norm
  have hPhi_x0_ne : Phi x0 ≠ 0 := fun h0 => hx0_ne (hPhi_inj x0 hx0_mem h0)
  have hPhi_norm_pos : 0 < ∑ S : Sect (univ : Finset (Fin n)) k, (Phi x0 S) ^ 2 := by
    have hex : ∃ S, Phi x0 S ≠ 0 := by
      by_contra h; push Not at h; exact hPhi_x0_ne (funext h)
    obtain ⟨S, hS⟩ := hex
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hS)
      (single_le_sum (fun T _ => sq_nonneg (Phi x0 T)) (mem_univ S))
  have hPhi_eig : ∀ S : Sect (univ : Finset (Fin n)) k,
      tokLap w univ k (Phi x0) S = lam * Phi x0 S := by
    intro S
    rw [← hPhi_Aop x0 S, hx0_eig]
    dsimp only [Phi]
    simp only [Pi.smul_apply, smul_eq_mul]
    have hpull : ∑ tab : Tabloid n, polytabloid (TS S) tab * (lam * x0 tab) =
        lam * ∑ tab : Tabloid n, polytabloid (TS S) tab * x0 tab := by
      rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
    rw [hpull]; ring
  have hlam_le_muSec : lam ≤ muSec w univ k := by
    have hE : tokEnergy w univ k (Phi x0) =
        lam * ∑ S : Sect (univ : Finset (Fin n)) k, (Phi x0 S) ^ 2 := by
      unfold tokEnergy
      simp_rw [hPhi_eig]
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => by ring
    have hle := tokEnergy_le_muSec w hw univ k (Phi x0)
    rw [hE] at hle
    nlinarith
  have hlam_le_mu : lam ≤ mu w univ k := hlam_le_muSec.trans (muSec_le_mu w univ le_rfl)
  unfold minEigenvalue
  refine le_csInf ?_ ?_
  · exact ⟨energy w x0 / ∑ tab, (x0 tab) ^ 2, x0, hx0_mem, hx0_ne, rfl⟩
  · rintro _ ⟨x, hx_mem, hx_ne, rfl⟩
    have hx_pos : 0 < ∑ tab : Tabloid n, (x tab) ^ 2 := by
      have hex : ∃ tab, x tab ≠ 0 := by by_contra h; push Not at h; exact hx_ne (funext h)
      obtain ⟨tab, htab⟩ := hex
      exact lt_of_lt_of_le (sq_pos_of_ne_zero htab)
        (single_le_sum (fun t _ => sq_nonneg (x t)) (mem_univ tab))
    rw [le_div_iff₀ hx_pos]
    have h1 := hAop_energy x
    have h2 := hx0_max x hx_mem
    have h3 : lam * ∑ tab, (x tab) ^ 2 ≤ mu w univ k * ∑ tab, (x tab) ^ 2 :=
      mul_le_mul_of_nonneg_right hlam_le_mu hx_pos.le
    linarith

private lemma proof_body :
    ∀ (n : ℕ) (τ : Rows n), isPartition τ → (∀ i, τ i ≤ 2) →
      ∀ w : Fin n → Fin n → ℝ, (∀ i j, i < j → 0 ≤ w i j) →
      let W := fun A : Finset (Fin n) =>
        ∑ i ∈ A, ∑ j ∈ A, if i < j then w i j else 0
      ∃ (r : ℕ) (F : Finset (Fin n) → ℕ → ℝ),
        (∑ i ∈ univ.filter (fun i : Fin n => i.val < r), τ i) = n ∧
        F univ (n - r) ≤ minEigenvalue τ w ∧
        (∀ A, 2 * W A ≤ F A 0) ∧
        ∀ A k, 2 * W A ≤ F A (k + 1) ∨
          ∃ i ∈ A, ∃ j ∈ A, i < j ∧ W A - w i j - W ((A.erase i).erase j) +
            F ((A.erase i).erase j) k ≤ F A (k + 1) := by
  classical
  intro n τ hτ h2 w hw W
  let r : ℕ := (univ.filter (fun i : Fin n => 0 < τ i)).card
  let F : Finset (Fin n) → ℕ → ℝ := fun A k => 2 * W A - mu w A k
  refine ⟨r, F, ?_, ?_, ?_, ?_⟩
  · have hsub : univ.filter (fun i : Fin n => 0 < τ i) = univ.filter (fun i : Fin n => i.val < r) := by
      have hcard_eq : (univ.filter (fun i : Fin n => 0 < τ i)).card = r := rfl
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        have hsub_le : univ.filter (fun j : Fin n => j.val ≤ i.val) ⊆
            univ.filter (fun j : Fin n => 0 < τ j) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          have := hτ.1 (show j ≤ i from hj)
          omega
        have hc := card_le_card hsub_le
        have hc_le : (univ.filter (fun j : Fin n => j.val ≤ i.val)).card = i.val + 1 := by
          have : univ.filter (fun j : Fin n => j.val ≤ i.val) =
              (range (i.val + 1)).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and]
            constructor
            · intro hj
              exact ⟨⟨j.val, mem_range.mpr (by omega)⟩, rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩
              exact Nat.lt_succ_iff.mp (mem_range.mp hx)
          rw [this, card_image_of_injective _ (fun a b h => by
            apply Subtype.ext; exact congrArg Fin.val h), card_attach, card_range]
        omega
      · intro hir
        by_contra h0
        have hτi : τ i = 0 := by omega
        have hsub_lt : univ.filter (fun j : Fin n => 0 < τ j) ⊆
            univ.filter (fun j : Fin n => j.val < i.val) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          by_contra hge
          have := hτ.1 (show i ≤ j from not_lt.mp hge)
          omega
        have hc := card_le_card hsub_lt
        have hc_lt : (univ.filter (fun j : Fin n => j.val < i.val)).card = i.val := by
          have : univ.filter (fun j : Fin n => j.val < i.val) =
              (range i.val).attach.image (fun x => ⟨x.1, by have := mem_range.mp x.2; omega⟩) := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_image, mem_attach, true_and]
            constructor
            · intro hj
              exact ⟨⟨j.val, mem_range.mpr hj⟩, rfl⟩
            · rintro ⟨⟨x, hx⟩, rfl⟩
              exact mem_range.mp hx
          rw [this, card_image_of_injective _ (fun a b h => by
            apply Subtype.ext; exact congrArg Fin.val h), card_attach, card_range]
        omega
    rw [← hsub]
    calc ∑ i ∈ univ.filter (fun i : Fin n => 0 < τ i), τ i
        = ∑ i : Fin n, τ i := by
          refine sum_subset (filter_subset _ _) fun i _ hi => ?_
          simp only [mem_filter, mem_univ, true_and] at hi
          omega
      _ = n := hτ.2
  · exact specht_lower_bound τ hτ h2 w hw
  · intro A
    dsimp only [F]
    rw [mu_zero, sub_zero]
  · intro A k
    by_cases h0 : mu w A (k + 1) ≤ 0
    · left
      dsimp only [F]
      linarith
    · right
      have hpos : 0 < mu w A (k + 1) := lt_of_not_ge h0
      unfold mu at hpos
      obtain ⟨j, hj_mem, hj_eq⟩ := exists_mem_eq_sup' ⟨0, mem_range.mpr (Nat.succ_pos (k + 1))⟩
        (fun j => muSec w A j)
      have hj_le : j ≤ k + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj_mem)
      have hj_pos : 0 < muSec w A j := by linarith
      have hj1 : 1 ≤ j := by
        by_contra hlt
        have hj0 : j = 0 := by omega
        subst hj0
        rw [muSec_zero] at hj_pos
        exact lt_irrefl 0 hj_pos
      obtain ⟨i, hi, j', hj', hij, hstep⟩ := one_edge_step w hw A j hj1 hj_pos
      refine ⟨i, hi, j', hj', hij, ?_⟩
      have hdiff := sum_W_diff w A hi hj' hij
      have hmu_le : muSec w ((A.erase i).erase j') (j - 1) ≤ mu w ((A.erase i).erase j') k :=
        muSec_le_mu w ((A.erase i).erase j') (by omega)
      have hmu_eq : mu w A (k + 1) = muSec w A j := hj_eq
      dsimp only [F, W] at hdiff ⊢
      linarith

end OMA.P_arxiv_2610_22151_R3_H1

theorem OMA.solution : OMA.R_arxiv_2610_22151_R3.H1 :=
  OMA.P_arxiv_2610_22151_R3_H1.proof_body


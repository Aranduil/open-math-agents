import OMAStatements.S_cameron_praeger_block_transitive_six_designs

-- Reduction of: cameron-praeger-block-transitive-six-designs
-- Credit: @para1lel
-- Proves unconditionally:
--   (1) Design parameter descent from t=6 down to s=0..5 with exact identities lam_s * (k - s) = (v - s) * lam_{s+1}.
--   (2) Complementary design duality: B^c is a block-transitive 6-(v, v-k, lam^c) design with the same
--       automorphism group, proving k + 7 <= v (hence 14 <= v) and normalizing WLOG to 7 <= k and 2*k <= v.
--   (3) Cameron-Praeger (1993) Theorem 2.1: Aut(B) is 1-, 2-, and 3-homogeneous on Fin v via elementary
--       integer double-counting of orbit indicator sums against design parameters.
--   (4) Alt(v) is not contained in Aut(B) for any proper nonempty uniform block set with k + 2 <= v.
-- Splits the normalized minimal core into three genuinely distinct mathematical subproblems:
--   H1: Aut(B) is 3-homogeneous but not 3-transitive (Kantor 1972 classification without CFSG).
--   H2: Aut(B) is 3-transitive and lam = 1 (Steiner 6-designs; Huber 2010 / Wang-Huang-Liu 2026).
--   H3: Aut(B) is 3-transitive and 2 <= lam (general lambda open frontier; Huang-Liu-Wang 2026).

namespace OMA.R_cameron_praeger_block_transitive_six_designs_R1

open OMA.S_cameron_praeger_block_transitive_six_designs (IsDesign IsAutomorphism IsBlockTransitive)

def H1 : Prop :=
  ∀ (v k lam : ℕ) (B : Finset (Finset (Fin v))),
    0 < lam → 7 ≤ k → 2 * k ≤ v → IsDesign 6 k lam B → B.Nonempty →
    B ≠ Finset.powersetCard k Finset.univ → IsBlockTransitive B →
    (∀ S₁ S₂ : Finset (Fin v), S₁.card = 3 → S₂.card = 3 →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ S₁.image σ = S₂) →
    (∃ σ : Equiv.Perm (Fin v), Equiv.Perm.sign σ = 1 ∧ ¬ IsAutomorphism σ B) →
    ¬ (∀ x₁ x₂ x₃ y₁ y₂ y₃ : Fin v,
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ ∧ σ x₃ = y₃) →
    False

def H2 : Prop :=
  ∀ (v k : ℕ) (B : Finset (Finset (Fin v))),
    7 ≤ k → 2 * k ≤ v → IsDesign 6 k 1 B → B.Nonempty →
    B ≠ Finset.powersetCard k Finset.univ → IsBlockTransitive B →
    (∃ σ : Equiv.Perm (Fin v), Equiv.Perm.sign σ = 1 ∧ ¬ IsAutomorphism σ B) →
    (∀ x₁ x₂ x₃ y₁ y₂ y₃ : Fin v,
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ ∧ σ x₃ = y₃) →
    False

def H3 : Prop :=
  ∀ (v k lam : ℕ) (B : Finset (Finset (Fin v))),
    2 ≤ lam → 7 ≤ k → 2 * k ≤ v → IsDesign 6 k lam B → B.Nonempty →
    B ≠ Finset.powersetCard k Finset.univ → IsBlockTransitive B →
    (∃ σ : Equiv.Perm (Fin v), Equiv.Perm.sign σ = 1 ∧ ¬ IsAutomorphism σ B) →
    (∀ x₁ x₂ x₃ y₁ y₂ y₃ : Fin v,
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ ∧ σ x₃ = y₃) →
    False

section Helpers

private lemma isDesign_descent {v s k lam : ℕ} {B : Finset (Finset (Fin v))}
    (hsk : s + 1 ≤ k) (hD : IsDesign (s + 1) k lam B) :
    ∃ lam' : ℕ, IsDesign s k lam' B ∧ lam' * (k - s) = (v - s) * lam := by
  have hcount : ∀ S : Finset (Fin v), S.card = s →
      (B.filter (fun b => S ⊆ b)).card * (k - s) = (v - s) * lam := by
    intro S hS
    let lhs := ∑ b ∈ B.filter (fun b => S ⊆ b), (b \ S).card
    have hlhs : lhs = (B.filter (fun b => S ⊆ b)).card * (k - s) := by
      dsimp only [lhs]
      have hterm : ∀ b ∈ B.filter (fun b => S ⊆ b), (b \ S).card = k - s := by
        intro b hb
        rw [Finset.mem_filter] at hb
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hb.2, hD.1 b hb.1, hS]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hrhs : lhs = ∑ x ∈ Finset.univ \ S, (B.filter (fun b => insert x S ⊆ b)).card := by
      dsimp only [lhs]
      have h1 : ∀ b ∈ B.filter (fun b => S ⊆ b),
          (b \ S).card = ∑ x ∈ Finset.univ \ S, if x ∈ b then 1 else 0 := by
        intro b _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    have hconst : ∑ x ∈ Finset.univ \ S, (B.filter (fun b => insert x S ⊆ b)).card = (v - s) * lam := by
      have hterm : ∀ x ∈ Finset.univ \ S, (B.filter (fun b => insert x S ⊆ b)).card = lam := by
        intro x hx
        have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        exact hD.2 (insert x S) (by rw [Finset.card_insert_of_notMem hxS, hS])
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_fin, hS]
    omega
  refine ⟨(v - s) * lam / (k - s), ⟨hD.1, fun S hS => ?_⟩, ?_⟩
  · have hc := hcount S hS
    have hpos : 0 < k - s := by omega
    rw [← hc, Nat.mul_div_cancel _ hpos]
  · by_cases hsv : s ≤ v
    · let S0 : Finset (Fin v) := Finset.univ.filter (fun x : Fin v => x.val < s)
      have hS0 : S0.card = s := by
        have : S0 = Finset.univ.image (fun t : Fin s => (⟨t.val, by omega⟩ : Fin v)) := by
          ext x
          simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨fun hx => ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ => by rw [← ht]; exact t.isLt⟩
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro a b h; exact Fin.ext (congrArg (Fin.val : Fin v → ℕ) h)
      have hc := hcount S0 hS0
      have hpos : 0 < k - s := by omega
      rw [← hc, Nat.mul_div_cancel _ hpos]
    · have : v - s = 0 := by omega
      simp [this]

private lemma isDesign_all_below {v t k lam : ℕ} {B : Finset (Finset (Fin v))}
    (htk : t ≤ k) (hD : IsDesign t k lam B) :
    ∀ s ≤ t, ∃ lam_s : ℕ, IsDesign s k lam_s B := by
  intro s hst
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hst
  induction d generalizing s with
  | zero =>
    have : s = t := by omega
    subst this
    exact ⟨lam, hD⟩
  | succ d ih =>
    obtain ⟨lam1, hD1⟩ := ih (s + 1) (by omega) (by omega)
    obtain ⟨lam0, hD0, _⟩ := isDesign_descent (by omega) hD1
    exact ⟨lam0, hD0⟩

private lemma disjoint_count_const {v t k lam : ℕ} {B : Finset (Finset (Fin v))}
    (htk : t ≤ k) (hD : IsDesign t k lam B) :
    ∀ c : ℕ, ∀ a : ℕ, a + c ≤ t →
      ∃ N : ℕ, ∀ A C : Finset (Fin v), A.card = a → C.card = c → Disjoint A C →
        (B.filter (fun b => A ⊆ b ∧ Disjoint C b)).card = N := by
  intro c
  induction c with
  | zero =>
    intro a hat
    obtain ⟨lam_a, hDa⟩ := isDesign_all_below htk hD a (by omega)
    refine ⟨lam_a, fun A C hA hC _ => ?_⟩
    have hCe : C = ∅ := Finset.card_eq_zero.mp hC
    subst hCe
    simpa using hDa.2 A hA
  | succ c ih =>
    intro a hac
    obtain ⟨N1, hN1⟩ := ih a (by omega)
    obtain ⟨N2, hN2⟩ := ih (a + 1) (by omega)
    refine ⟨N1 - N2, fun A C hA hC hdisj => ?_⟩
    have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxC⟩ := hCne
    let C' := C.erase x
    have hC'card : C'.card = c := by rw [Finset.card_erase_of_mem hxC, hC]; omega
    have hxA : x ∉ A := Finset.disjoint_right.mp hdisj hxC
    have hdisj1 : Disjoint A C' := hdisj.mono_right (Finset.erase_subset x C)
    have hdisj2 : Disjoint (insert x A) C' := by
      rw [Finset.disjoint_insert_left]
      exact ⟨Finset.notMem_erase x C, hdisj1⟩
    have h1 := hN1 A C' hA hC'card hdisj1
    have h2 := hN2 (insert x A) C' (by rw [Finset.card_insert_of_notMem hxA, hA]) hC'card hdisj2
    have hpart : (B.filter (fun b => A ⊆ b ∧ Disjoint C' b)).card =
        (B.filter (fun b => insert x A ⊆ b ∧ Disjoint C' b)).card +
        (B.filter (fun b => A ⊆ b ∧ Disjoint C b)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_union, Finset.insert_subset_iff, C']
        constructor
        · rintro ⟨hb, hAb, hC'b⟩
          by_cases hxb : x ∈ b
          · left; exact ⟨hb, ⟨hxb, hAb⟩, hC'b⟩
          · right
            refine ⟨hb, hAb, ?_⟩
            rw [Finset.disjoint_left]
            intro y hyC hyb
            by_cases hyx : y = x
            · exact hxb (hyx ▸ hyb)
            · exact Finset.disjoint_left.mp hC'b (Finset.mem_erase.mpr ⟨hyx, hyC⟩) hyb
        · rintro (⟨hb, ⟨_, hAb⟩, hC'b⟩ | ⟨hb, hAb, hCb⟩)
          · exact ⟨hb, hAb, hC'b⟩
          · exact ⟨hb, hAb, hCb.mono_left (Finset.erase_subset x C)⟩
      · rw [Finset.disjoint_left]
        intro b hb1 hb2
        rw [Finset.mem_filter] at hb1 hb2
        exact Finset.disjoint_left.mp hb2.2.2 hxC (Finset.insert_subset_iff.mp hb1.2.1).1
    omega

private lemma compl_involution {v : ℕ} :
    Function.Involutive (fun b : Finset (Fin v) => Finset.univ \ b) := by
  intro b
  ext x
  simp

private lemma isDesign_compl {v t k lam : ℕ} {B : Finset (Finset (Fin v))}
    (htk : t ≤ k) (hD : IsDesign t k lam B) :
    ∀ s ≤ t, ∃ lam_s : ℕ, IsDesign s (v - k) lam_s (B.image (fun b => Finset.univ \ b)) := by
  intro s hst
  obtain ⟨N, hN⟩ := disjoint_count_const htk hD s 0 (by omega)
  refine ⟨N, ?_, ?_⟩
  · intro b' hb'
    rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hD.1 b hb]
  · intro S hS
    have h1 := hN ∅ S rfl hS (Finset.disjoint_empty_left S)
    rw [← h1]
    refine Finset.card_bij (fun b' _ => Finset.univ \ b') ?_ ?_ ?_
    · intro b' hb'
      rw [Finset.mem_filter] at hb' ⊢
      rcases Finset.mem_image.mp hb'.1 with ⟨b, hb, rfl⟩
      have hb_inv : Finset.univ \ (Finset.univ \ b) = b := compl_involution b
      rw [hb_inv]
      refine ⟨hb, Finset.empty_subset _, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxS hxb
      exact (Finset.mem_sdiff.mp (hb'.2 hxS)).2 hxb
    · intro b₁ _ b₂ _ heq
      have := congrArg (fun b : Finset (Fin v) => Finset.univ \ b) heq
      simpa [compl_involution.eq_iff] using this
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨Finset.univ \ b, ?_, compl_involution b⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_image.mpr ⟨b, hb.1, rfl⟩, ?_⟩
      intro x hxS
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hb.2.2 hxS⟩

private lemma isAutomorphism_compl_iff {v : ℕ} (σ : Equiv.Perm (Fin v)) (B : Finset (Finset (Fin v))) :
    IsAutomorphism σ (B.image (fun b => Finset.univ \ b)) ↔ IsAutomorphism σ B := by
  have hcomm : ∀ b : Finset (Fin v), (Finset.univ \ b).image σ = Finset.univ \ b.image σ := by
    intro b
    ext y
    simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxb, rfl⟩ hmem
      rcases hmem with ⟨x', hx'b, heq⟩
      exact hxb (σ.injective heq ▸ hx'b)
    · intro hnot
      exact ⟨σ.symm y, fun h => hnot ⟨σ.symm y, h, Equiv.apply_symm_apply σ y⟩, Equiv.apply_symm_apply σ y⟩
  unfold IsAutomorphism
  constructor
  · intro h
    ext c
    have hc : Finset.univ \ c ∈ (B.image (fun b => Finset.univ \ b)).image (fun b => b.image σ) ↔
        Finset.univ \ c ∈ B.image (fun b => Finset.univ \ b) := by rw [h]
    simp only [Finset.mem_image] at hc ⊢
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hmem : Finset.univ \ b.image σ ∈ B.image (fun b => Finset.univ \ b) := by
        rw [← h]
        exact Finset.mem_image.mpr ⟨Finset.univ \ b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, hcomm b⟩
      rcases Finset.mem_image.mp hmem with ⟨b', hb', heq⟩
      have : b' = b.image σ := compl_involution.injective heq
      rwa [← this]
    · intro hcB
      have hmem : Finset.univ \ c ∈ (B.image (fun b => Finset.univ \ b)).image (fun b => b.image σ) := by
        rw [h]
        exact Finset.mem_image.mpr ⟨c, hcB, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨b', hb', heq⟩
      rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
      rw [hcomm b] at heq
      exact ⟨b, hb, compl_involution.injective heq⟩
  · intro h
    ext c
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      rw [hcomm b]
      exact ⟨b.image σ, h ▸ Finset.mem_image.mpr ⟨b, hb, rfl⟩, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      have hb' : b ∈ B.image (fun a => a.image σ) := h.symm ▸ hb
      rcases Finset.mem_image.mp hb' with ⟨a, ha, rfl⟩
      exact ⟨Finset.univ \ a, ⟨a, ha, rfl⟩, hcomm a⟩

private lemma isBlockTransitive_compl {v : ℕ} {B : Finset (Finset (Fin v))}
    (hbt : IsBlockTransitive B) :
    IsBlockTransitive (B.image (fun b => Finset.univ \ b)) := by
  intro b₁' hb₁' b₂' hb₂'
  rcases Finset.mem_image.mp hb₁' with ⟨b₁, hb₁, rfl⟩
  rcases Finset.mem_image.mp hb₂' with ⟨b₂, hb₂, rfl⟩
  obtain ⟨σ, hσ, himg⟩ := hbt b₁ hb₁ b₂ hb₂
  refine ⟨σ, (isAutomorphism_compl_iff σ B).mpr hσ, ?_⟩
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hxb, rfl⟩ hy
    rw [← himg, Finset.mem_image] at hy
    rcases hy with ⟨x', hx', heq⟩
    exact hxb (σ.injective heq ▸ hx')
  · intro hy
    refine ⟨σ.symm y, fun hx => hy ?_, Equiv.apply_symm_apply σ y⟩
    rw [← himg]
    exact Finset.mem_image.mpr ⟨σ.symm y, hx, Equiv.apply_symm_apply σ y⟩

private lemma k_add_seven_le_v {v k lam : ℕ} {B : Finset (Finset (Fin v))}
    (hk : 6 < k) (hkv : k < v) (hD : IsDesign 6 k lam B)
    (hne : B.Nonempty) (hprop : B ≠ Finset.powersetCard k Finset.univ) :
    k + 7 ≤ v := by
  by_contra hlt
  have hle6 : v - k ≤ 6 := by omega
  let Bc := B.image (fun b => Finset.univ \ b)
  obtain ⟨lam', hDc⟩ := isDesign_compl (by omega) hD (v - k) hle6
  have hfilter : ∀ S : Finset (Fin v), S.card = v - k →
      (Bc.filter (fun b' => S ⊆ b')).card = if S ∈ Bc then 1 else 0 := by
    intro S hS
    have heq : Bc.filter (fun b' => S ⊆ b') = if S ∈ Bc then {S} else ∅ := by
      split_ifs with hmem
      · ext b'
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hb', hSb⟩
          exact (Finset.eq_of_subset_of_card_le hSb (by rw [hDc.1 b' hb', hS])).symm
        · rintro rfl; exact ⟨hmem, Finset.Subset.refl _⟩
      · ext b'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hb', hSb⟩
        have : S = b' := Finset.eq_of_subset_of_card_le hSb (by rw [hDc.1 b' hb', hS])
        exact hmem (this ▸ hb')
    rw [heq]
    split_ifs <;> simp
  obtain ⟨b0, hb0⟩ := hne
  have hb0c : Finset.univ \ b0 ∈ Bc := Finset.mem_image.mpr ⟨b0, hb0, rfl⟩
  have hcard0 : (Finset.univ \ b0).card = v - k := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hD.1 b0 hb0]
  have hlam1 : lam' = 1 := by
    have h1 := hDc.2 (Finset.univ \ b0) hcard0
    rw [hfilter _ hcard0, if_pos hb0c] at h1
    omega
  apply hprop
  ext b
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  constructor
  · exact hD.1 b
  · intro hbcard
    have hccard : (Finset.univ \ b).card = v - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hbcard]
    have h1 := hDc.2 (Finset.univ \ b) hccard
    rw [hfilter _ hccard, hlam1] at h1
    have hmemc : Finset.univ \ b ∈ Bc := by
      by_contra hnot
      rw [if_neg hnot] at h1
      omega
    rcases Finset.mem_image.mp hmemc with ⟨b', hb', heq⟩
    have : b' = b := compl_involution.injective heq
    rwa [← this]

private lemma isAutomorphism_symm {v : ℕ} {σ : Equiv.Perm (Fin v)} {B : Finset (Finset (Fin v))}
    (hσ : IsAutomorphism σ B) : IsAutomorphism σ.symm B := by
  unfold IsAutomorphism at hσ ⊢
  ext c
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hb' : b ∈ B.image (fun a => a.image σ) := hσ.symm ▸ hb
    rcases Finset.mem_image.mp hb' with ⟨a, ha, rfl⟩
    have heq : (a.image σ).image σ.symm = a := by
      rw [Finset.image_image]; simp
    rwa [heq]
  · intro hc
    refine ⟨c.image σ, hσ ▸ Finset.mem_image.mpr ⟨c, hc, rfl⟩, ?_⟩
    rw [Finset.image_image]; simp

private lemma isAutomorphism_mul {v : ℕ} {σ τ : Equiv.Perm (Fin v)} {B : Finset (Finset (Fin v))}
    (hσ : IsAutomorphism σ B) (hτ : IsAutomorphism τ B) : IsAutomorphism (σ * τ) B := by
  unfold IsAutomorphism at hσ hτ ⊢
  have hcomp : B.image (fun b => b.image (σ * τ)) = (B.image (fun b => b.image τ)).image (fun b => b.image σ) := by
    rw [Finset.image_image]
    refine Finset.image_congr (fun b _ => ?_)
    dsimp only [Function.comp_apply]
    ext y
    simp only [Finset.mem_image, Equiv.Perm.mul_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨τ x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [hcomp, hτ, hσ]

private lemma point_transitive_of_design {v k lam1 lam2 : ℕ} {B : Finset (Finset (Fin v))}
    (hk : 1 ≤ k) (hkv : k < v) (hlam2 : 0 < lam2)
    (hD1 : IsDesign 1 k lam1 B) (hD2 : IsDesign 2 k lam2 B)
    (hrel12 : lam1 * (k - 1) = (v - 1) * lam2)
    (hbt : IsBlockTransitive B) (hne : B.Nonempty) :
    ∀ x y : Fin v, ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x = y := by
  classical
  intro x0 y0
  let u : Fin v → ℤ := fun x => if ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x0 = x then 1 else 0
  have hu_inv : ∀ (σ : Equiv.Perm (Fin v)), IsAutomorphism σ B → ∀ x : Fin v, u (σ x) = u x := by
    intro σ hσ x
    dsimp only [u]
    have hiff : (∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ τ x0 = σ x) ↔
        (∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ τ x0 = x) := by
      constructor
      · rintro ⟨τ, hτ, htx⟩
        exact ⟨σ.symm * τ, isAutomorphism_mul (isAutomorphism_symm hσ) hτ, by simp [htx]⟩
      · rintro ⟨τ, hτ, htx⟩
        exact ⟨σ * τ, isAutomorphism_mul hσ hτ, by simp [htx]⟩
    by_cases h : ∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ τ x0 = x
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  obtain ⟨b0, hb0⟩ := hne
  let c : ℤ := ∑ z ∈ b0, u z
  have hc_const : ∀ b ∈ B, ∑ z ∈ b, u z = c := by
    intro b hb
    obtain ⟨σ, hσ, rfl⟩ := hbt b0 hb0 b hb
    rw [Finset.sum_image (fun _ _ _ _ h => σ.injective h)]
    exact Finset.sum_congr rfl (fun z _ => hu_inv σ hσ z)
  have hpoint : ∀ x : Fin v, ((lam1 : ℤ) - (lam2 : ℤ)) * u x + (lam2 : ℤ) * (∑ z : Fin v, u z) = (lam1 : ℤ) * c := by
    intro x
    have hlhs : ∑ b ∈ B.filter (fun b => {x} ⊆ b), ∑ z ∈ b, u z = (lam1 : ℤ) * c := by
      rw [Finset.sum_congr rfl (fun b hb => hc_const b (Finset.mem_filter.mp hb).1)]
      rw [Finset.sum_const, hD1.2 {x} (Finset.card_singleton x), nsmul_eq_mul]
    have hrhs : ∑ b ∈ B.filter (fun b => {x} ⊆ b), ∑ z ∈ b, u z =
        ((lam1 : ℤ) - (lam2 : ℤ)) * u x + (lam2 : ℤ) * (∑ z : Fin v, u z) := by
      have h1 : ∀ b ∈ B.filter (fun b => {x} ⊆ b),
          ∑ z ∈ b, u z = ∑ z : Fin v, if z ∈ b then u z else 0 := by
        intro b _
        rw [← Finset.sum_filter (s := Finset.univ)]
        congr 1; ext z; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hinner : ∀ z : Fin v,
          (∑ b ∈ B.filter (fun b => {x} ⊆ b), if z ∈ b then u z else 0) =
          (if z = x then (lam1 : ℤ) else (lam2 : ℤ)) * u z := by
        intro z
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        by_cases hzx : z = x
        · subst hzx
          rw [if_pos rfl]
          have : (B.filter (fun b => {z} ⊆ b)).filter (fun b => z ∈ b) = B.filter (fun b => {z} ⊆ b) := by
            ext b; simp [Finset.singleton_subset_iff]
          rw [this, hD1.2 {z} (Finset.card_singleton z)]
        · rw [if_neg hzx]
          have : (B.filter (fun b => {x} ⊆ b)).filter (fun b => z ∈ b) = B.filter (fun b => ({x, z} : Finset (Fin v)) ⊆ b) := by
            ext b; simp only [Finset.mem_filter, Finset.singleton_subset_iff, Finset.insert_subset_iff]; tauto
          rw [this, hD2.2 {x, z} (Finset.card_pair (Ne.symm hzx))]
      rw [Finset.sum_congr rfl (fun z _ => hinner z)]
      have hsplit : ∑ z : Fin v, (if z = x then (lam1 : ℤ) else (lam2 : ℤ)) * u z =
          ((lam1 : ℤ) - (lam2 : ℤ)) * u x + ∑ z : Fin v, (lam2 : ℤ) * u z := by
        have hrew : ∀ z : Fin v, (if z = x then (lam1 : ℤ) else (lam2 : ℤ)) * u z =
            (if z = x then ((lam1 : ℤ) - (lam2 : ℤ)) * u x else 0) + (lam2 : ℤ) * u z := by
          intro z; split_ifs with h <;> [subst h; skip] <;> ring
        rw [Finset.sum_congr rfl (fun z _ => hrew z), Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      rw [hsplit, ← Finset.mul_sum]
    omega
  have hdiff_ne : (lam1 : ℤ) - (lam2 : ℤ) ≠ 0 := by
    have hlt : lam2 < lam1 := by
      have h1 : lam2 * (k - 1) < (v - 1) * lam2 := by
        have hk1 : k - 1 < v - 1 := by omega
        calc lam2 * (k - 1) = (k - 1) * lam2 := Nat.mul_comm _ _
          _ < (v - 1) * lam2 := Nat.mul_lt_mul_of_pos_right hk1 hlam2
      rw [← hrel12] at h1
      exact Nat.lt_of_mul_lt_mul_right h1
    omega
  have hu_eq : u y0 = u x0 := by
    have h1 := hpoint y0
    have h2 := hpoint x0
    have hmul : ((lam1 : ℤ) - (lam2 : ℤ)) * (u y0 - u x0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hdiff_ne
    · linarith
  have hux0 : u x0 = 1 := by
    dsimp only [u]
    rw [if_pos ⟨1, by unfold IsAutomorphism; ext b; simp, rfl⟩]
  rw [hux0] at hu_eq
  dsimp only [u] at hu_eq
  by_contra hnot
  rw [if_neg hnot] at hu_eq
  omega

private lemma two_homogeneous_of_design {v k lam2 lam3 lam4 : ℕ} {B : Finset (Finset (Fin v))}
    (hk : 3 < k) (hkv : k + 2 ≤ v) (hlam4 : 0 < lam4)
    (hD2 : IsDesign 2 k lam2 B) (hD3 : IsDesign 3 k lam3 B) (hD4 : IsDesign 4 k lam4 B)
    (hrel23 : lam2 * (k - 2) = (v - 2) * lam3)
    (hrel34 : lam3 * (k - 3) = (v - 3) * lam4)
    (hbt : IsBlockTransitive B) (hne : B.Nonempty)
    (hpt : ∀ x y : Fin v, ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x = y) :
    ∀ S₁ S₂ : Finset (Fin v), S₁.card = 2 → S₂.card = 2 →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ S₁.image σ = S₂ := by
  classical
  intro S0 Q0 hS0 hQ0
  let u : Finset (Fin v) → ℤ := fun P =>
    if ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ S0.image σ = P then 1 else 0
  have hu_inv : ∀ (σ : Equiv.Perm (Fin v)), IsAutomorphism σ B → ∀ P : Finset (Fin v), u (P.image σ) = u P := by
    intro σ hσ P
    dsimp only [u]
    have hiff : (∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ S0.image τ = P.image σ) ↔
        (∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ S0.image τ = P) := by
      constructor
      · rintro ⟨τ, hτ, himg⟩
        refine ⟨σ.symm * τ, isAutomorphism_mul (isAutomorphism_symm hσ) hτ, ?_⟩
        ext y; simp only [Finset.mem_image, Equiv.Perm.mul_apply]
        have : S0.image (σ.symm * τ) = (S0.image τ).image σ.symm := by
          rw [Finset.image_image]; rfl
        have h2 : (S0.image (σ.symm * τ)) = P := by
          rw [this, himg, Finset.image_image]; simp
        rw [← h2]; simp [Finset.mem_image]
      · rintro ⟨τ, hτ, himg⟩
        refine ⟨σ * τ, isAutomorphism_mul hσ hτ, ?_⟩
        rw [← himg, Finset.image_image]; rfl
    by_cases h : ∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ S0.image τ = P
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  obtain ⟨b0, hb0⟩ := hne
  let c : ℤ := ∑ P ∈ b0.powersetCard 2, u P
  have hc_const : ∀ b ∈ B, ∑ P ∈ b.powersetCard 2, u P = c := by
    intro b hb
    obtain ⟨σ, hσ, rfl⟩ := hbt b0 hb0 b hb
    have himg : (b0.image σ).powersetCard 2 = (b0.powersetCard 2).image (fun P => P.image σ) := by
      ext P
      simp only [Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨P.image σ.symm, ⟨?_, by rw [Finset.card_image_of_injective _ σ.symm.injective, hcard]⟩,
          by rw [Finset.image_image]; simp⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (hsub hy) with ⟨z, hz, heq⟩
        rwa [← heq, Equiv.symm_apply_apply]
      · rintro ⟨A, ⟨hsub, hcard⟩, rfl⟩
        exact ⟨Finset.image_subset_image hsub, by rw [Finset.card_image_of_injective _ σ.injective, hcard]⟩
    rw [himg, Finset.sum_image (fun A _ A' _ h => by
      have := congrArg (fun S => S.image σ.symm) h
      simpa [Finset.image_image] using this)]
    exact Finset.sum_congr rfl (fun P _ => hu_inv σ hσ P)
  let x0 : Fin v := ⟨0, by omega⟩
  let D : ℤ := ∑ P ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin v))).filter (fun P => x0 ∈ P), u P
  have hD_const : ∀ x : Fin v,
      ∑ P ∈ (Finset.powersetCard 2 (Finset.univ : Finset (Fin v))).filter (fun P => x ∈ P), u P = D := by
    intro x
    obtain ⟨σ, hσ, rfl⟩ := hpt x0 x
    have himg : ((Finset.powersetCard 2 (Finset.univ : Finset (Fin v))).filter (fun P => σ x0 ∈ P)) =
        ((Finset.powersetCard 2 (Finset.univ : Finset (Fin v))).filter (fun P => x0 ∈ P)).image (fun P => P.image σ) := by
      ext P
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, hmem⟩
        refine ⟨P.image σ.symm, ⟨by rw [Finset.card_image_of_injective _ σ.symm.injective, hcard],
          Finset.mem_image.mpr ⟨σ x0, hmem, Equiv.symm_apply_apply σ x0⟩⟩, by rw [Finset.image_image]; simp⟩
      · rintro ⟨A, ⟨hcard, hmem⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective _ σ.injective, hcard],
          Finset.mem_image.mpr ⟨x0, hmem, rfl⟩⟩
    rw [himg, Finset.sum_image (fun A _ A' _ h => by
      have := congrArg (fun S => S.image σ.symm) h
      simpa [Finset.image_image] using this)]
    exact Finset.sum_congr rfl (fun P _ => hu_inv σ hσ P)
  let T : ℤ := ∑ P ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin v)), u P
  have hpair_eq : ∀ Q : Finset (Fin v), Q.card = 2 →
      ((lam2 : ℤ) - 2 * (lam3 : ℤ) + (lam4 : ℤ)) * u Q +
      (2 * (lam3 : ℤ) - 2 * (lam4 : ℤ)) * D + (lam4 : ℤ) * T = (lam2 : ℤ) * c := by
    intro Q hQ
    let P2 := Finset.powersetCard 2 (Finset.univ : Finset (Fin v))
    have hlhs : ∑ b ∈ B.filter (fun b => Q ⊆ b), ∑ P ∈ b.powersetCard 2, u P = (lam2 : ℤ) * c := by
      rw [Finset.sum_congr rfl (fun b hb => hc_const b (Finset.mem_filter.mp hb).1)]
      rw [Finset.sum_const, hD2.2 Q hQ, nsmul_eq_mul]
    have hswap : ∑ b ∈ B.filter (fun b => Q ⊆ b), ∑ P ∈ b.powersetCard 2, u P =
        ∑ P ∈ P2, ((B.filter (fun b => P ∪ Q ⊆ b)).card : ℤ) * u P := by
      have h1 : ∀ b ∈ B.filter (fun b => Q ⊆ b),
          ∑ P ∈ b.powersetCard 2, u P = ∑ P ∈ P2, if P ⊆ b then u P else 0 := by
        intro b _
        rw [← Finset.sum_filter (s := P2)]
        congr 1
        ext P
        simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact and_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 3
      ext b
      simp only [Finset.mem_filter, Finset.union_subset_iff]; tauto
    have hpart : ∀ g : Finset (Fin v) → ℤ,
        ∑ P ∈ P2, g P =
          (∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 0), g P) +
          (∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 1), g P) +
          (∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 2), g P) := by
      intro g
      have hsub : P2 = (P2.filter (fun P => (P ∩ Q).card = 0) ∪ P2.filter (fun P => (P ∩ Q).card = 1)) ∪
          P2.filter (fun P => (P ∩ Q).card = 2) := by
        ext P
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hP
          have hle : (P ∩ Q).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hQ
          by_cases h0 : (P ∩ Q).card = 0
          · left; left; exact ⟨hP, h0⟩
          · by_cases h1 : (P ∩ Q).card = 1
            · left; right; exact ⟨hP, h1⟩
            · right; exact ⟨hP, by omega⟩
        · rintro ((h | h) | h) <;> exact h.1
      conv_lhs => rw [hsub]
      rw [Finset.sum_union, Finset.sum_union]
      · rw [Finset.disjoint_left]; intro P h1 h2; rw [Finset.mem_filter] at h1 h2; omega
      · rw [Finset.disjoint_left]; intro P h1 h2
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
        rw [Finset.mem_filter] at h2
        rcases h1 with h1 | h1 <;> omega
    let S2 := ∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 2), u P
    let S1 := ∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 1), u P
    let S0' := ∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 0), u P
    have hS2 : S2 = u Q := by
      dsimp only [S2]
      have : P2.filter (fun P => (P ∩ Q).card = 2) = {Q} := by
        ext P
        simp only [P2, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hP, hinter⟩
          have h1 : P ∩ Q = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : P ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact h1.symm.trans h2
        · rintro rfl; simp [hQ]
      rw [this, Finset.sum_singleton]
    have hS1 : S1 + 2 * S2 = 2 * D := by
      have hDsum : ∑ x ∈ Q, ∑ P ∈ P2.filter (fun P => x ∈ P), u P = 2 * D := by
        rw [Finset.sum_congr rfl (fun x _ => hD_const x), Finset.sum_const, hQ, nsmul_eq_mul]
        ring
      rw [← hDsum]
      have hrew : ∑ x ∈ Q, ∑ P ∈ P2.filter (fun P => x ∈ P), u P =
          ∑ P ∈ P2, ((P ∩ Q).card : ℤ) * u P := by
        have h1 : ∀ x ∈ Q, ∑ P ∈ P2.filter (fun P => x ∈ P), u P = ∑ P ∈ P2, if x ∈ P then u P else 0 :=
          fun x _ => Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 3
        ext x; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm
      rw [hrew, hpart]
      have hc0 : ∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 0), ((P ∩ Q).card : ℤ) * u P = 0 :=
        Finset.sum_eq_zero (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
      have hc1 : ∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 1), ((P ∩ Q).card : ℤ) * u P = S1 :=
        Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
      have hc2 : ∑ P ∈ P2.filter (fun P => (P ∩ Q).card = 2), ((P ∩ Q).card : ℤ) * u P = 2 * S2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
      rw [hc0, hc1, hc2, zero_add]
    have hTsum : S0' + S1 + S2 = T := (hpart u).symm
    have htot : ∑ P ∈ P2, ((B.filter (fun b => P ∪ Q ⊆ b)).card : ℤ) * u P =
        (lam4 : ℤ) * S0' + (lam3 : ℤ) * S1 + (lam2 : ℤ) * S2 := by
      rw [hpart]
      congr 1
      · congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun P hP => ?_)
          rw [Finset.mem_filter] at hP
          have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP.1).2
          have hunion : (P ∪ Q).card = 4 := by
            have := Finset.card_union_add_card_inter P Q; omega
          rw [hD4.2 (P ∪ Q) hunion]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun P hP => ?_)
          rw [Finset.mem_filter] at hP
          have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP.1).2
          have hunion : (P ∪ Q).card = 3 := by
            have := Finset.card_union_add_card_inter P Q; omega
          rw [hD3.2 (P ∪ Q) hunion]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun P hP => ?_)
        rw [Finset.mem_filter] at hP
        have hPcard : P.card = 2 := (Finset.mem_powersetCard.mp hP.1).2
        have hunion : (P ∪ Q).card = 2 := by
          have := Finset.card_union_add_card_inter P Q; omega
        rw [hD2.2 (P ∪ Q) hunion]
    have hS0' : S0' = T - S1 - S2 := by linarith
    have hS1' : S1 = 2 * D - 2 * S2 := by linarith
    rw [← hlhs, hswap, htot, hS0', hS1', hS2]
    ring
  have hcoeff_ne : (lam2 : ℤ) - 2 * (lam3 : ℤ) + (lam4 : ℤ) ≠ 0 := by
    have hr23 : (lam2 : ℤ) * ((k : ℤ) - 2) = ((v : ℤ) - 2) * (lam3 : ℤ) := by
      have h1 : (lam2 * (k - 2) : ℕ) = (v - 2) * lam3 := hrel23
      have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
      push_cast [Nat.cast_sub (show 2 ≤ k by omega), Nat.cast_sub (show 2 ≤ v by omega)] at h2
      exact h2
    have hr34 : (lam3 : ℤ) * ((k : ℤ) - 3) = ((v : ℤ) - 3) * (lam4 : ℤ) := by
      have h1 : (lam3 * (k - 3) : ℕ) = (v - 3) * lam4 := hrel34
      have h2 := congrArg (Nat.cast : ℕ → ℤ) h1
      push_cast [Nat.cast_sub (show 3 ≤ k by omega), Nat.cast_sub (show 3 ≤ v by omega)] at h2
      exact h2
    have hmul : ((lam2 : ℤ) - 2 * (lam3 : ℤ) + (lam4 : ℤ)) * (((k : ℤ) - 2) * ((k : ℤ) - 3)) =
        (lam4 : ℤ) * ((v : ℤ) - (k : ℤ)) * ((v : ℤ) - (k : ℤ) - 1) := by
      have h1 : (lam2 : ℤ) * (((k : ℤ) - 2) * ((k : ℤ) - 3)) = ((v : ℤ) - 2) * ((v : ℤ) - 3) * (lam4 : ℤ) := by
        calc (lam2 : ℤ) * (((k : ℤ) - 2) * ((k : ℤ) - 3))
            = ((lam2 : ℤ) * ((k : ℤ) - 2)) * ((k : ℤ) - 3) := by ring
          _ = (((v : ℤ) - 2) * (lam3 : ℤ)) * ((k : ℤ) - 3) := by rw [hr23]
          _ = ((v : ℤ) - 2) * ((lam3 : ℤ) * ((k : ℤ) - 3)) := by ring
          _ = ((v : ℤ) - 2) * (((v : ℤ) - 3) * (lam4 : ℤ)) := by rw [hr34]
          _ = ((v : ℤ) - 2) * ((v : ℤ) - 3) * (lam4 : ℤ) := by ring
      have h2 : (lam3 : ℤ) * (((k : ℤ) - 2) * ((k : ℤ) - 3)) = ((k : ℤ) - 2) * ((v : ℤ) - 3) * (lam4 : ℤ) := by
        calc (lam3 : ℤ) * (((k : ℤ) - 2) * ((k : ℤ) - 3))
            = ((k : ℤ) - 2) * ((lam3 : ℤ) * ((k : ℤ) - 3)) := by ring
          _ = ((k : ℤ) - 2) * (((v : ℤ) - 3) * (lam4 : ℤ)) := by rw [hr34]
          _ = ((k : ℤ) - 2) * ((v : ℤ) - 3) * (lam4 : ℤ) := by ring
      linarith
    intro h0
    rw [h0, zero_mul] at hmul
    have hpos : (0 : ℤ) < (lam4 : ℤ) * ((v : ℤ) - (k : ℤ)) * ((v : ℤ) - (k : ℤ) - 1) := by
      have h1 : (0 : ℤ) < (lam4 : ℤ) := by exact_mod_cast hlam4
      have h2 : (0 : ℤ) < (v : ℤ) - (k : ℤ) := by omega
      have h3 : (0 : ℤ) < (v : ℤ) - (k : ℤ) - 1 := by omega
      exact mul_pos (mul_pos h1 h2) h3
    linarith
  have hu_eq : u Q0 = u S0 := by
    have h1 := hpair_eq Q0 hQ0
    have h2 := hpair_eq S0 hS0
    have hmul : ((lam2 : ℤ) - 2 * (lam3 : ℤ) + (lam4 : ℤ)) * (u Q0 - u S0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hcoeff_ne
    · linarith
  have huS0 : u S0 = 1 := by
    dsimp only [u]
    rw [if_pos ⟨1, by unfold IsAutomorphism; ext b; simp, by simp⟩]
  rw [huS0] at hu_eq
  dsimp only [u] at hu_eq
  by_contra hnot
  rw [if_neg hnot] at hu_eq
  omega

private lemma three_hom_coeff_ne {v k lam3 lam4 lam5 lam6 : ℕ}
    (hk : 6 < k) (hkv : k + 3 ≤ v) (hlam6 : 0 < lam6)
    (hrel34 : lam3 * (k - 3) = (v - 3) * lam4)
    (hrel45 : lam4 * (k - 4) = (v - 4) * lam5)
    (hrel56 : lam5 * (k - 5) = (v - 5) * lam6) :
    (lam3 : ℤ) - 3 * (lam4 : ℤ) + 3 * (lam5 : ℤ) - (lam6 : ℤ) ≠ 0 := by
  have hr34 : (lam3 : ℤ) * ((k : ℤ) - 3) = ((v : ℤ) - 3) * (lam4 : ℤ) := by
    have h2 := congrArg (Nat.cast : ℕ → ℤ) hrel34
    push_cast [Nat.cast_sub (show 3 ≤ k by omega), Nat.cast_sub (show 3 ≤ v by omega)] at h2
    exact h2
  have hr45 : (lam4 : ℤ) * ((k : ℤ) - 4) = ((v : ℤ) - 4) * (lam5 : ℤ) := by
    have h2 := congrArg (Nat.cast : ℕ → ℤ) hrel45
    push_cast [Nat.cast_sub (show 4 ≤ k by omega), Nat.cast_sub (show 4 ≤ v by omega)] at h2
    exact h2
  have hr56 : (lam5 : ℤ) * ((k : ℤ) - 5) = ((v : ℤ) - 5) * (lam6 : ℤ) := by
    have h2 := congrArg (Nat.cast : ℕ → ℤ) hrel56
    push_cast [Nat.cast_sub (show 5 ≤ k by omega), Nat.cast_sub (show 5 ≤ v by omega)] at h2
    exact h2
  have hmul : ((lam3 : ℤ) - 3 * (lam4 : ℤ) + 3 * (lam5 : ℤ) - (lam6 : ℤ)) *
      (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)) =
      (lam6 : ℤ) * ((v : ℤ) - (k : ℤ)) * ((v : ℤ) - (k : ℤ) - 1) * ((v : ℤ) - (k : ℤ) - 2) := by
    have h3 : (lam3 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)) =
        ((v : ℤ) - 3) * ((v : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ) := by
      calc (lam3 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5))
          = ((lam3 : ℤ) * ((k : ℤ) - 3)) * ((k : ℤ) - 4) * ((k : ℤ) - 5) := by ring
        _ = (((v : ℤ) - 3) * (lam4 : ℤ)) * ((k : ℤ) - 4) * ((k : ℤ) - 5) := by rw [hr34]
        _ = ((v : ℤ) - 3) * ((lam4 : ℤ) * ((k : ℤ) - 4)) * ((k : ℤ) - 5) := by ring
        _ = ((v : ℤ) - 3) * (((v : ℤ) - 4) * (lam5 : ℤ)) * ((k : ℤ) - 5) := by rw [hr45]
        _ = ((v : ℤ) - 3) * ((v : ℤ) - 4) * ((lam5 : ℤ) * ((k : ℤ) - 5)) := by ring
        _ = ((v : ℤ) - 3) * ((v : ℤ) - 4) * (((v : ℤ) - 5) * (lam6 : ℤ)) := by rw [hr56]
        _ = ((v : ℤ) - 3) * ((v : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ) := by ring
    have h4 : (lam4 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)) =
        ((k : ℤ) - 3) * ((v : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ) := by
      calc (lam4 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5))
          = ((k : ℤ) - 3) * ((lam4 : ℤ) * ((k : ℤ) - 4)) * ((k : ℤ) - 5) := by ring
        _ = ((k : ℤ) - 3) * (((v : ℤ) - 4) * (lam5 : ℤ)) * ((k : ℤ) - 5) := by rw [hr45]
        _ = ((k : ℤ) - 3) * ((v : ℤ) - 4) * ((lam5 : ℤ) * ((k : ℤ) - 5)) := by ring
        _ = ((k : ℤ) - 3) * ((v : ℤ) - 4) * (((v : ℤ) - 5) * (lam6 : ℤ)) := by rw [hr56]
        _ = ((k : ℤ) - 3) * ((v : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ) := by ring
    have h5 : (lam5 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)) =
        ((k : ℤ) - 3) * ((k : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ) := by
      calc (lam5 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5))
          = ((k : ℤ) - 3) * ((k : ℤ) - 4) * ((lam5 : ℤ) * ((k : ℤ) - 5)) := by ring
        _ = ((k : ℤ) - 3) * ((k : ℤ) - 4) * (((v : ℤ) - 5) * (lam6 : ℤ)) := by rw [hr56]
        _ = ((k : ℤ) - 3) * ((k : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ) := by ring
    calc ((lam3 : ℤ) - 3 * (lam4 : ℤ) + 3 * (lam5 : ℤ) - (lam6 : ℤ)) *
            (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5))
        = (lam3 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5))
          - 3 * ((lam4 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)))
          + 3 * ((lam5 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)))
          - (lam6 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)) := by ring
      _ = ((v : ℤ) - 3) * ((v : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ)
          - 3 * (((k : ℤ) - 3) * ((v : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ))
          + 3 * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((v : ℤ) - 5) * (lam6 : ℤ))
          - (lam6 : ℤ) * (((k : ℤ) - 3) * ((k : ℤ) - 4) * ((k : ℤ) - 5)) := by rw [h3, h4, h5]
      _ = (lam6 : ℤ) * ((v : ℤ) - (k : ℤ)) * ((v : ℤ) - (k : ℤ) - 1) * ((v : ℤ) - (k : ℤ) - 2) := by ring
  intro h0
  rw [h0, zero_mul] at hmul
  have h1 : (0 : ℤ) < (lam6 : ℤ) := by exact_mod_cast hlam6
  have h2 : (0 : ℤ) < (v : ℤ) - (k : ℤ) := by omega
  have h3 : (0 : ℤ) < (v : ℤ) - (k : ℤ) - 1 := by omega
  have h4 : (0 : ℤ) < (v : ℤ) - (k : ℤ) - 2 := by omega
  have hpos : (0 : ℤ) < (lam6 : ℤ) * ((v : ℤ) - (k : ℤ)) * ((v : ℤ) - (k : ℤ) - 1) * ((v : ℤ) - (k : ℤ) - 2) :=
    mul_pos (mul_pos (mul_pos h1 h2) h3) h4
  linarith

private lemma three_hom_double_count {v k lam3 lam4 lam5 lam6 : ℕ} {B : Finset (Finset (Fin v))}
    (hD3 : IsDesign 3 k lam3 B) (hD4 : IsDesign 4 k lam4 B)
    (hD5 : IsDesign 5 k lam5 B) (hD6 : IsDesign 6 k lam6 B)
    (u : Finset (Fin v) → ℤ) (c D1 D2 T : ℤ)
    (hc_const : ∀ b ∈ B, ∑ P ∈ b.powersetCard 3, u P = c)
    (hD1_const : ∀ x : Fin v,
      ∑ P ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin v))).filter (fun P => x ∈ P), u P = D1)
    (hD2_const : ∀ E : Finset (Fin v), E.card = 2 →
      ∑ P ∈ (Finset.powersetCard 3 (Finset.univ : Finset (Fin v))).filter (fun P => E ⊆ P), u P = D2)
    (hT : T = ∑ P ∈ Finset.powersetCard 3 (Finset.univ : Finset (Fin v)), u P)
    (Q : Finset (Fin v)) (hQ : Q.card = 3) :
    ((lam3 : ℤ) - 3 * (lam4 : ℤ) + 3 * (lam5 : ℤ) - (lam6 : ℤ)) * u Q +
    (3 * (lam4 : ℤ) - 6 * (lam5 : ℤ) + 3 * (lam6 : ℤ)) * D2 +
    (3 * (lam5 : ℤ) - 3 * (lam6 : ℤ)) * D1 + (lam6 : ℤ) * T = (lam3 : ℤ) * c := by
  classical
  let P3 := Finset.powersetCard 3 (Finset.univ : Finset (Fin v))
  have hlhs : ∑ b ∈ B.filter (fun b => Q ⊆ b), ∑ P ∈ b.powersetCard 3, u P = (lam3 : ℤ) * c := by
    rw [Finset.sum_congr rfl (fun b hb => hc_const b (Finset.mem_filter.mp hb).1)]
    rw [Finset.sum_const, hD3.2 Q hQ, nsmul_eq_mul]
  have hswap : ∑ b ∈ B.filter (fun b => Q ⊆ b), ∑ P ∈ b.powersetCard 3, u P =
      ∑ P ∈ P3, ((B.filter (fun b => P ∪ Q ⊆ b)).card : ℤ) * u P := by
    have h1 : ∀ b ∈ B.filter (fun b => Q ⊆ b),
        ∑ P ∈ b.powersetCard 3, u P = ∑ P ∈ P3, if P ⊆ b then u P else 0 := by
      intro b _
      rw [← Finset.sum_filter (s := P3)]
      congr 1; ext P
      simp only [P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact and_comm
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 3; ext b; simp only [Finset.mem_filter, Finset.union_subset_iff]; tauto
  have hpart : ∀ g : Finset (Fin v) → ℤ,
      ∑ P ∈ P3, g P =
        (∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 0), g P) +
        (∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 1), g P) +
        (∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 2), g P) +
        (∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 3), g P) := by
    intro g
    have hsub : P3 = ((P3.filter (fun P => (P ∩ Q).card = 0) ∪ P3.filter (fun P => (P ∩ Q).card = 1)) ∪
        P3.filter (fun P => (P ∩ Q).card = 2)) ∪ P3.filter (fun P => (P ∩ Q).card = 3) := by
      ext P
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hP
        have hle : (P ∩ Q).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_right).trans_eq hQ
        by_cases h0 : (P ∩ Q).card = 0
        · left; left; left; exact ⟨hP, h0⟩
        · by_cases h1 : (P ∩ Q).card = 1
          · left; left; right; exact ⟨hP, h1⟩
          · by_cases h2 : (P ∩ Q).card = 2
            · left; right; exact ⟨hP, h2⟩
            · right; exact ⟨hP, by omega⟩
      · rintro (((h | h) | h) | h) <;> exact h.1
    conv_lhs => rw [hsub]
    rw [Finset.sum_union, Finset.sum_union, Finset.sum_union]
    · rw [Finset.disjoint_left]; intro P h1 h2; rw [Finset.mem_filter] at h1 h2; omega
    · rw [Finset.disjoint_left]; intro P h1 h2
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at h1
      rw [Finset.mem_filter] at h2; rcases h1 with h1 | h1 <;> omega
    · rw [Finset.disjoint_left]; intro P h1 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with ((h1 | h1) | h1) <;> omega
  let S3 := ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 3), u P
  let S2 := ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 2), u P
  let S1 := ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 1), u P
  let S0' := ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 0), u P
  have hS3 : S3 = u Q := by
    dsimp only [S3]
    have : P3.filter (fun P => (P ∩ Q).card = 3) = {Q} := by
      ext P
      simp only [P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hP, hinter⟩
        have h1 : P ∩ Q = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have h2 : P ∩ Q = Q := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact h1.symm.trans h2
      · rintro rfl; simp [hQ]
    rw [this, Finset.sum_singleton]
  have hS2 : S2 + 3 * S3 = 3 * D2 := by
    have hD2sum : ∑ E ∈ Q.powersetCard 2, ∑ P ∈ P3.filter (fun P => E ⊆ P), u P = 3 * D2 := by
      rw [Finset.sum_congr rfl (fun E hE => hD2_const E (Finset.mem_powersetCard.mp hE).2)]
      rw [Finset.sum_const, Finset.card_powersetCard, hQ, nsmul_eq_mul]
      norm_num
    rw [← hD2sum]
    have hrew : ∑ E ∈ Q.powersetCard 2, ∑ P ∈ P3.filter (fun P => E ⊆ P), u P =
        ∑ P ∈ P3, (((P ∩ Q).card.choose 2 : ℕ) : ℤ) * u P := by
      have h1 : ∀ E ∈ Q.powersetCard 2, ∑ P ∈ P3.filter (fun P => E ⊆ P), u P =
          ∑ P ∈ P3, if E ⊆ P then u P else 0 := fun E _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      have : (Q.powersetCard 2).filter (fun E => E ⊆ P) = (P ∩ Q).powersetCard 2 := by
        ext E; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]; tauto
      rw [this, Finset.card_powersetCard]
    rw [hrew, hpart]
    have hc0 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 0), (((P ∩ Q).card.choose 2 : ℕ) : ℤ) * u P = 0 :=
      Finset.sum_eq_zero (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
    have hc1 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 1), (((P ∩ Q).card.choose 2 : ℕ) : ℤ) * u P = 0 :=
      Finset.sum_eq_zero (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
    have hc2 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 2), (((P ∩ Q).card.choose 2 : ℕ) : ℤ) * u P = S2 :=
      Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; norm_num)
    have hc3 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 3), (((P ∩ Q).card.choose 2 : ℕ) : ℤ) * u P = 3 * S3 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; norm_num)
    rw [hc0, hc1, hc2, hc3]; ring
  have hS1 : S1 + 2 * S2 + 3 * S3 = 3 * D1 := by
    have hD1sum : ∑ x ∈ Q, ∑ P ∈ P3.filter (fun P => x ∈ P), u P = 3 * D1 := by
      rw [Finset.sum_congr rfl (fun x _ => hD1_const x), Finset.sum_const, hQ, nsmul_eq_mul]
      norm_num
    rw [← hD1sum]
    have hrew : ∑ x ∈ Q, ∑ P ∈ P3.filter (fun P => x ∈ P), u P =
        ∑ P ∈ P3, ((P ∩ Q).card : ℤ) * u P := by
      have h1 : ∀ x ∈ Q, ∑ P ∈ P3.filter (fun P => x ∈ P), u P = ∑ P ∈ P3, if x ∈ P then u P else 0 :=
        fun x _ => Finset.sum_filter _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 3; ext x; simp only [Finset.mem_filter, Finset.mem_inter]; exact and_comm
    rw [hrew, hpart]
    have hc0 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 0), ((P ∩ Q).card : ℤ) * u P = 0 :=
      Finset.sum_eq_zero (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
    have hc1 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 1), ((P ∩ Q).card : ℤ) * u P = S1 :=
      Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
    have hc2 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 2), ((P ∩ Q).card : ℤ) * u P = 2 * S2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
    have hc3 : ∑ P ∈ P3.filter (fun P => (P ∩ Q).card = 3), ((P ∩ Q).card : ℤ) * u P = 3 * S3 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]; simp)
    rw [hc0, hc1, hc2, hc3]; ring
  have hTsum : S0' + S1 + S2 + S3 = T := by rw [hT]; exact (hpart u).symm
  have htot : ∑ P ∈ P3, ((B.filter (fun b => P ∪ Q ⊆ b)).card : ℤ) * u P =
      (lam6 : ℤ) * S0' + (lam5 : ℤ) * S1 + (lam4 : ℤ) * S2 + (lam3 : ℤ) * S3 := by
    rw [hpart]
    congr 1; congr 1; congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [Finset.mem_filter] at hP
      have hPcard : P.card = 3 := (Finset.mem_powersetCard.mp hP.1).2
      have hunion : (P ∪ Q).card = 6 := by have := Finset.card_union_add_card_inter P Q; omega
      rw [hD6.2 (P ∪ Q) hunion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [Finset.mem_filter] at hP
      have hPcard : P.card = 3 := (Finset.mem_powersetCard.mp hP.1).2
      have hunion : (P ∪ Q).card = 5 := by have := Finset.card_union_add_card_inter P Q; omega
      rw [hD5.2 (P ∪ Q) hunion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [Finset.mem_filter] at hP
      have hPcard : P.card = 3 := (Finset.mem_powersetCard.mp hP.1).2
      have hunion : (P ∪ Q).card = 4 := by have := Finset.card_union_add_card_inter P Q; omega
      rw [hD4.2 (P ∪ Q) hunion]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun P hP => ?_)
      rw [Finset.mem_filter] at hP
      have hPcard : P.card = 3 := (Finset.mem_powersetCard.mp hP.1).2
      have hunion : (P ∪ Q).card = 3 := by have := Finset.card_union_add_card_inter P Q; omega
      rw [hD3.2 (P ∪ Q) hunion]
  have hS0' : S0' = T - S1 - S2 - S3 := by linarith
  have hS1' : S1 = 3 * D1 - 2 * S2 - 3 * S3 := by linarith
  have hS2' : S2 = 3 * D2 - 3 * S3 := by linarith
  rw [← hlhs, hswap, htot, hS0', hS1', hS2', hS3]
  ring

private lemma three_homogeneous_of_design {v k lam3 lam4 lam5 lam6 : ℕ} {B : Finset (Finset (Fin v))}
    (hk : 6 < k) (hkv : k + 3 ≤ v) (hlam6 : 0 < lam6)
    (hD3 : IsDesign 3 k lam3 B) (hD4 : IsDesign 4 k lam4 B)
    (hD5 : IsDesign 5 k lam5 B) (hD6 : IsDesign 6 k lam6 B)
    (hrel34 : lam3 * (k - 3) = (v - 3) * lam4)
    (hrel45 : lam4 * (k - 4) = (v - 4) * lam5)
    (hrel56 : lam5 * (k - 5) = (v - 5) * lam6)
    (hbt : IsBlockTransitive B) (hne : B.Nonempty)
    (hpt : ∀ x y : Fin v, ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x = y)
    (h2h : ∀ S₁ S₂ : Finset (Fin v), S₁.card = 2 → S₂.card = 2 →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ S₁.image σ = S₂) :
    ∀ S₁ S₂ : Finset (Fin v), S₁.card = 3 → S₂.card = 3 →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ S₁.image σ = S₂ := by
  classical
  intro S0 Q0 hS0 hQ0
  let u : Finset (Fin v) → ℤ := fun P =>
    if ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ S0.image σ = P then 1 else 0
  have hu_inv : ∀ (σ : Equiv.Perm (Fin v)), IsAutomorphism σ B → ∀ P : Finset (Fin v), u (P.image σ) = u P := by
    intro σ hσ P
    dsimp only [u]
    have hiff : (∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ S0.image τ = P.image σ) ↔
        (∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ S0.image τ = P) := by
      constructor
      · rintro ⟨τ, hτ, himg⟩
        refine ⟨σ.symm * τ, isAutomorphism_mul (isAutomorphism_symm hσ) hτ, ?_⟩
        have : S0.image (σ.symm * τ) = (S0.image τ).image σ.symm := by
          rw [Finset.image_image]; rfl
        rw [this, himg, Finset.image_image]; simp
      · rintro ⟨τ, hτ, himg⟩
        refine ⟨σ * τ, isAutomorphism_mul hσ hτ, ?_⟩
        rw [← himg, Finset.image_image]; rfl
    by_cases h : ∃ τ : Equiv.Perm (Fin v), IsAutomorphism τ B ∧ S0.image τ = P
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  let P3 := Finset.powersetCard 3 (Finset.univ : Finset (Fin v))
  obtain ⟨b0, hb0⟩ := hne
  let c : ℤ := ∑ P ∈ b0.powersetCard 3, u P
  have hc_const : ∀ b ∈ B, ∑ P ∈ b.powersetCard 3, u P = c := by
    intro b hb
    obtain ⟨σ, hσ, rfl⟩ := hbt b0 hb0 b hb
    have himg : (b0.image σ).powersetCard 3 = (b0.powersetCard 3).image (fun P => P.image σ) := by
      ext P
      simp only [Finset.mem_powersetCard, Finset.mem_image]
      constructor
      · rintro ⟨hsub, hcard⟩
        refine ⟨P.image σ.symm, ⟨?_, by rw [Finset.card_image_of_injective _ σ.symm.injective, hcard]⟩,
          by rw [Finset.image_image]; simp⟩
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp (hsub hy) with ⟨z, hz, heq⟩
        rwa [← heq, Equiv.symm_apply_apply]
      · rintro ⟨A, ⟨hsub, hcard⟩, rfl⟩
        exact ⟨Finset.image_subset_image hsub, by rw [Finset.card_image_of_injective _ σ.injective, hcard]⟩
    rw [himg, Finset.sum_image (fun A _ A' _ h => by
      have := congrArg (fun S => S.image σ.symm) h
      simpa [Finset.image_image] using this)]
    exact Finset.sum_congr rfl (fun P _ => hu_inv σ hσ P)
  let x0 : Fin v := ⟨0, by omega⟩
  let D1 : ℤ := ∑ P ∈ P3.filter (fun P => x0 ∈ P), u P
  have hD1_const : ∀ x : Fin v, ∑ P ∈ P3.filter (fun P => x ∈ P), u P = D1 := by
    intro x
    obtain ⟨σ, hσ, rfl⟩ := hpt x0 x
    have himg : P3.filter (fun P => σ x0 ∈ P) = (P3.filter (fun P => x0 ∈ P)).image (fun P => P.image σ) := by
      ext P
      simp only [P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, hmem⟩
        refine ⟨P.image σ.symm, ⟨by rw [Finset.card_image_of_injective _ σ.symm.injective, hcard],
          Finset.mem_image.mpr ⟨σ x0, hmem, Equiv.symm_apply_apply σ x0⟩⟩, by rw [Finset.image_image]; simp⟩
      · rintro ⟨A, ⟨hcard, hmem⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective _ σ.injective, hcard],
          Finset.mem_image.mpr ⟨x0, hmem, rfl⟩⟩
    rw [himg, Finset.sum_image (fun A _ A' _ h => by
      have := congrArg (fun S => S.image σ.symm) h
      simpa [Finset.image_image] using this)]
    exact Finset.sum_congr rfl (fun P _ => hu_inv σ hσ P)
  let E0 : Finset (Fin v) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  have hE0 : E0.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  let D2 : ℤ := ∑ P ∈ P3.filter (fun P => E0 ⊆ P), u P
  have hD2_const : ∀ E : Finset (Fin v), E.card = 2 → ∑ P ∈ P3.filter (fun P => E ⊆ P), u P = D2 := by
    intro E hE
    obtain ⟨σ, hσ, rfl⟩ := h2h E0 E hE0 hE
    have himg : P3.filter (fun P => E0.image σ ⊆ P) = (P3.filter (fun P => E0 ⊆ P)).image (fun P => P.image σ) := by
      ext P
      simp only [P3, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hcard, hsub⟩
        refine ⟨P.image σ.symm, ⟨by rw [Finset.card_image_of_injective _ σ.symm.injective, hcard], ?_⟩,
          by rw [Finset.image_image]; simp⟩
        intro x hx
        exact Finset.mem_image.mpr ⟨σ x, hsub (Finset.mem_image.mpr ⟨x, hx, rfl⟩), Equiv.symm_apply_apply σ x⟩
      · rintro ⟨A, ⟨hcard, hsub⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective _ σ.injective, hcard], Finset.image_subset_image hsub⟩
    rw [himg, Finset.sum_image (fun A _ A' _ h => by
      have := congrArg (fun S => S.image σ.symm) h
      simpa [Finset.image_image] using this)]
    exact Finset.sum_congr rfl (fun P _ => hu_inv σ hσ P)
  let T : ℤ := ∑ P ∈ P3, u P
  have hcoeff_ne := three_hom_coeff_ne hk hkv hlam6 hrel34 hrel45 hrel56
  have h1 := three_hom_double_count hD3 hD4 hD5 hD6 u c D1 D2 T hc_const hD1_const hD2_const rfl Q0 hQ0
  have h2 := three_hom_double_count hD3 hD4 hD5 hD6 u c D1 D2 T hc_const hD1_const hD2_const rfl S0 hS0
  have hu_eq : u Q0 = u S0 := by
    have hmul : ((lam3 : ℤ) - 3 * (lam4 : ℤ) + 3 * (lam5 : ℤ) - (lam6 : ℤ)) * (u Q0 - u S0) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h0 | h0
    · exact absurd h0 hcoeff_ne
    · linarith
  have huS0 : u S0 = 1 := by
    dsimp only [u]
    refine if_pos ⟨1, ?_, by simp⟩
    unfold IsAutomorphism
    ext b; simp
  rw [huS0] at hu_eq
  dsimp only [u] at hu_eq
  by_contra hnot
  rw [if_neg hnot] at hu_eq
  omega

private lemma not_alt_le_aut {v k : ℕ} {B : Finset (Finset (Fin v))}
    (hkv : k + 2 ≤ v) (hcards : ∀ b ∈ B, b.card = k)
    (hne : B.Nonempty) (hprop : B ≠ Finset.powersetCard k Finset.univ) :
    ∃ σ : Equiv.Perm (Fin v), Equiv.Perm.sign σ = 1 ∧ ¬ IsAutomorphism σ B := by
  classical
  have hsub : B ⊆ Finset.powersetCard k Finset.univ := fun b hb =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ b, hcards b hb⟩
  have hnot_sub : ¬ Finset.powersetCard k Finset.univ ⊆ B := fun h =>
    hprop (Finset.Subset.antisymm hsub h)
  obtain ⟨c, hc_mem, hc_notB⟩ := Finset.not_subset.mp hnot_sub
  have hc_card : c.card = k := (Finset.mem_powersetCard.mp hc_mem).2
  obtain ⟨b0, hb0⟩ := hne
  have hb0_card : b0.card = k := hcards b0 hb0
  have he1 : Fintype.card {x : Fin v // x ∈ b0} = Fintype.card {x : Fin v // x ∈ c} := by
    simp [hb0_card, hc_card]
  have he2 : Fintype.card {x : Fin v // x ∉ b0} = Fintype.card {x : Fin v // x ∉ c} := by
    rw [Fintype.card_of_subtype (Finset.univ \ b0) (by simp),
      Fintype.card_of_subtype (Finset.univ \ c) (by simp),
      Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.inter_univ,
      Finset.card_fin, hb0_card, hc_card]
  let e1 : {x : Fin v // x ∈ b0} ≃ {x : Fin v // x ∈ c} := Fintype.equivOfCardEq he1
  let e2 : {x : Fin v // x ∉ b0} ≃ {x : Fin v // x ∉ c} := Fintype.equivOfCardEq he2
  let τ : Equiv.Perm (Fin v) :=
    { toFun := fun x => if hx : x ∈ b0 then (e1 ⟨x, hx⟩).val else (e2 ⟨x, hx⟩).val
      invFun := fun y => if hy : y ∈ c then (e1.symm ⟨y, hy⟩).val else (e2.symm ⟨y, hy⟩).val
      left_inv := fun x => by
        by_cases hx : x ∈ b0
        · simp [hx, (e1 ⟨x, hx⟩).property]
        · simp [hx, (e2 ⟨x, hx⟩).property]
      right_inv := fun y => by
        by_cases hy : y ∈ c
        · simp [hy, (e1.symm ⟨y, hy⟩).property]
        · simp [hy, (e2.symm ⟨y, hy⟩).property] }
  have hτ_img : b0.image τ = c := by
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp only [τ, Equiv.coe_fn_mk, hx, ↓reduceDIte]
      exact (e1 ⟨x, hx⟩).property
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).val, (e1.symm ⟨y, hy⟩).property, ?_⟩
      simp [τ, (e1.symm ⟨y, hy⟩).property]
  by_cases hsign : Equiv.Perm.sign τ = 1
  · refine ⟨τ, hsign, fun haut => hc_notB ?_⟩
    rw [← hτ_img, ← haut]
    exact Finset.mem_image.mpr ⟨b0, hb0, rfl⟩
  · have hsign_neg : Equiv.Perm.sign τ = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
      · exact absurd h hsign
      · exact h
    have hcompl_ge : 2 ≤ (Finset.univ \ c).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hc_card]
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ c).card)
    have hxc : x ∉ c := (Finset.mem_sdiff.mp hx).2
    have hyc : y ∉ c := (Finset.mem_sdiff.mp hy).2
    let σ : Equiv.Perm (Fin v) := Equiv.swap x y * τ
    refine ⟨σ, ?_, fun haut => hc_notB ?_⟩
    · simp [σ, map_mul, Equiv.Perm.sign_swap hxy, hsign_neg]
    · have hσ_img : b0.image σ = c := by
        have h1 : b0.image σ = (b0.image τ).image (Equiv.swap x y) := by
          rw [Finset.image_image]; rfl
        rw [h1, hτ_img]
        ext z
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwx : w ≠ x := fun h => hxc (h ▸ hw)
          have hwy : w ≠ y := fun h => hyc (h ▸ hw)
          rwa [Equiv.swap_apply_of_ne_of_ne hwx hwy]
        · intro hz
          have hzx : z ≠ x := fun h => hxc (h ▸ hz)
          have hzy : z ≠ y := fun h => hyc (h ▸ hz)
          exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne hzx hzy⟩
      rw [← hσ_img, ← haut]
      exact Finset.mem_image.mpr ⟨b0, hb0, rfl⟩

private lemma reduce_core (h1 : H1) (h2 : H2) (h3 : H3)
    {v k lam : ℕ} {B : Finset (Finset (Fin v))}
    (hlam : 0 < lam) (hk : 7 ≤ k) (h2k : 2 * k ≤ v)
    (hD : IsDesign 6 k lam B) (hne : B.Nonempty)
    (hprop : B ≠ Finset.powersetCard k Finset.univ) (hbt : IsBlockTransitive B) : False := by
  obtain ⟨lam5, hD5, hrel56⟩ := isDesign_descent (by omega) hD
  obtain ⟨lam4, hD4, hrel45⟩ := isDesign_descent (by omega) hD5
  obtain ⟨lam3, hD3, hrel34⟩ := isDesign_descent (by omega) hD4
  obtain ⟨lam2, hD2, hrel23⟩ := isDesign_descent (by omega) hD3
  obtain ⟨lam1, hD1, hrel12⟩ := isDesign_descent (by omega) hD2
  have hpos_of_rel : ∀ {a b c d : ℕ}, a * b = c * d → 0 < c → 0 < d → 0 < a := by
    intro a b c d heq hc hd
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_mul] at heq
    have hcd : 0 < c * d := Nat.mul_pos hc hd
    omega
  have hlam5 : 0 < lam5 := hpos_of_rel hrel56 (by omega) hlam
  have hlam4 : 0 < lam4 := hpos_of_rel hrel45 (by omega) hlam5
  have hlam3 : 0 < lam3 := hpos_of_rel hrel34 (by omega) hlam4
  have hlam2 : 0 < lam2 := hpos_of_rel hrel23 (by omega) hlam3
  have hpt := point_transitive_of_design (by omega) (by omega) hlam2 hD1 hD2 hrel12 hbt hne
  have h2h := two_homogeneous_of_design (by omega) (by omega) hlam4 hD2 hD3 hD4 hrel23 hrel34 hbt hne hpt
  have h3h := three_homogeneous_of_design (by omega) (by omega) hlam hD3 hD4 hD5 hD hrel34 hrel45 hrel56 hbt hne hpt h2h
  have hnalt := not_alt_le_aut (by omega) hD.1 hne hprop
  by_cases h3t : ∀ x₁ x₂ x₃ y₁ y₂ y₃ : Fin v,
      x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → y₁ ≠ y₂ → y₁ ≠ y₃ → y₂ ≠ y₃ →
      ∃ σ : Equiv.Perm (Fin v), IsAutomorphism σ B ∧ σ x₁ = y₁ ∧ σ x₂ = y₂ ∧ σ x₃ = y₃
  · by_cases hlam1 : lam = 1
    · subst hlam1
      exact h2 v k B hk h2k hD hne hprop hbt hnalt h3t
    · exact h3 v k lam B (by omega) hk h2k hD hne hprop hbt hnalt h3t
  · exact h1 v k lam B hlam hk h2k hD hne hprop hbt h3h hnalt h3t

end Helpers

theorem main : H1 → H2 → H3 →
    type_of% @OMA.S_cameron_praeger_block_transitive_six_designs.main := by
  intro h1 h2 h3 v k lam B hlam hk hkv hD hne hprop hbt
  have hk7 : k + 7 ≤ v := k_add_seven_le_v hk hkv hD hne hprop
  by_cases h2k : 2 * k ≤ v
  · exact reduce_core h1 h2 h3 hlam (by omega) h2k hD hne hprop hbt
  · let Bc := B.image (fun b => Finset.univ \ b)
    obtain ⟨lamc, hDc⟩ := isDesign_compl (by omega) hD 6 (le_refl 6)
    have hnec : Bc.Nonempty := hne.image _
    have hpropc : Bc ≠ Finset.powersetCard (v - k) Finset.univ := by
      intro heq
      apply hprop
      ext b
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
      constructor
      · exact hD.1 b
      · intro hbcard
        have hccard : (Finset.univ \ b).card = v - k := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hbcard]
        have hmem : Finset.univ \ b ∈ Bc := by
          rw [heq]; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hccard⟩
        rcases Finset.mem_image.mp hmem with ⟨b', hb', hbe⟩
        have : b' = b := compl_involution.injective hbe
        rwa [← this]
    have hlamc : 0 < lamc := by
      obtain ⟨b0, hb0⟩ := hnec
      have hb0card : b0.card = v - k := hDc.1 b0 hb0
      obtain ⟨S, hSb0, hScard⟩ := Finset.exists_subset_card_eq (show 6 ≤ b0.card by omega)
      have hcnt := hDc.2 S hScard
      have hpos : 0 < (Bc.filter (fun b => S ⊆ b)).card :=
        Finset.card_pos.mpr ⟨b0, Finset.mem_filter.mpr ⟨hb0, hSb0⟩⟩
      rw [hcnt] at hpos
      exact hpos
    exact reduce_core h1 h2 h3 hlamc (by omega) (by omega) hDc hnec hpropc (isBlockTransitive_compl hbt)

end OMA.R_cameron_praeger_block_transitive_six_designs_R1

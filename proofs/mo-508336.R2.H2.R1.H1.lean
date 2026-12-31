import OMAReductions.R_mo_508336_R2_H2_R1

-- Step mo-508336.R2.H2.R1.H1: hypothesis H1 of reduction mo-508336.R2.H2.R1
-- Credit: @Falcury
-- H1 := ∀ (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (G : SimpleGraph (Fin 3 × ZMod N)),     G ≤ cyclicGraph A → (cycleGraph 4).Free G →     ∃ u l : ZMod N → ↥A → ℝ,       (∀ x a, bit (u x a) ∧ bit (l x a)) ∧       (G.edgeSet.ncard : ℝ) = ∑ x, ∑ a, (u x a + l x a) ∧       ∀ x y (a b : ↥A), a ≠ b → y = x + a.val - b.val →         u x a + l x b + u y b + l y a ≤ 3

/-!
Upper and lower edge indicators for Veronica Phan's three-layer graph.
Credit to @qixingyiguan for the reduction. We generalize @bigdegenenergy's
count in R2 to x-dependent filters and reuse the cycle embedding there.
See also @Cameron-Lyons's square exclusion argument in R1.H1.R1.H1,
based on @mwiederrecht's common-neighbor lemma and desk note 1022909.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/proofs/mo-508336.R1.H1.R1.H1.lean#L82-L98 (via LTS Wiki)
-/

namespace CyclicIncidences
open SimpleGraph OMA.S_mo_508336

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/reductions/mo-508336.R2.lean#L122-L142 (via LTS Wiki)
private lemma four_cycle {V : Type*} {G : SimpleGraph V} {p q r s : V}
    (hpq : G.Adj p q) (hqr : G.Adj q r) (hrs : G.Adj r s) (hsp : G.Adj s p)
    (hpr : p ≠ r) (hqs : q ≠ s) : ¬ (cycleGraph 4).Free G := by
  have hpq' := hpq.symm
  have hqr' := hqr.symm
  have hrs' := hrs.symm
  have hsp' := hsp.symm
  have n₁ := hpq.ne
  have n₂ := hqr.ne
  have n₃ := hrs.ne
  have n₄ := hsp.ne
  let f : Fin 4 → V := ![p, q, r, s]
  intro hfree
  apply hfree
  refine ⟨{ toHom := { toFun := f, map_rel' := ?_ }, injective' := ?_ }⟩
  · intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | (simp [f]; assumption) | (exfalso; revert h; decide)
  · change Function.Injective f
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f, eq_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d5987ffc13c396492d361c681c2abc9e36599fa/reductions/mo-508336.R2.lean#L46-L120 (via LTS Wiki)
private lemma count {N : ℕ} [NeZero N] {A : Finset (ZMod N)}
    {G : SimpleGraph (Fin 3 × ZMod N)} [DecidableRel G.Adj] (hle : G ≤ cyclicGraph A) :
    (G.edgeSet.ncard : ℝ) = ∑ x : ZMod N, ∑ a : ↥A,
      ((if G.Adj (2, x + a.val) (1, x) then (1 : ℝ) else 0) +
       (if G.Adj (0, x - a.val) (1, x) then (1 : ℝ) else 0)) := by
  let f : ZMod N × ↥A → Sym2 (Fin 3 × ZMod N) :=
    fun p => s((2, p.1 + p.2.val), (1, p.1))
  let g : ZMod N × ↥A → Sym2 (Fin 3 × ZMod N) :=
    fun p => s((0, p.1 - p.2.val), (1, p.1))
  let U := Finset.univ.filter (fun p : ZMod N × ↥A => G.Adj (2, p.1 + p.2.val) (1, p.1))
  let L := Finset.univ.filter (fun p : ZMod N × ↥A => G.Adj (0, p.1 - p.2.val) (1, p.1))
  let S := f '' (U : Set (ZMod N × ↥A))
  let T := g '' (L : Set (ZMod N × ↥A))
  have hf : Function.Injective f := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hab, hxy⟩ | ⟨hbad, _⟩
    · have he : x = y := congrArg Prod.snd hxy
      subst y
      exact Prod.ext rfl (Subtype.ext (add_left_cancel (congrArg Prod.snd hab)))
    · exact ((by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst hbad)).elim
  have hg : Function.Injective g := by
    rintro ⟨x, a⟩ ⟨y, b⟩ h
    rcases Sym2.eq_iff.mp h with ⟨hab, hxy⟩ | ⟨hbad, _⟩
    · have he : x = y := congrArg Prod.snd hxy
      subst y
      exact Prod.ext rfl (Subtype.ext (sub_right_injective (congrArg Prod.snd hab)))
    · exact ((by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst hbad)).elim
  have hdisj : Disjoint S T := by
    apply Set.disjoint_left.mpr
    rintro e ⟨⟨x, a⟩, _, rfl⟩ ⟨⟨y, b⟩, _, h⟩
    rcases Sym2.eq_iff.mp h with ⟨hbad, _⟩ | ⟨hbad, _⟩
    · exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst hbad)
    · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst hbad)
  have horient (u v : Fin 3 × ZMod N) (h : G.Adj u v) (hv : v.1 = 1)
      (hu : (u.1 = 2 ∧ ∃ a ∈ A, v.2 = u.2 - a) ∨
        (u.1 = 0 ∧ ∃ a ∈ A, v.2 = u.2 + a)) : s(u, v) ∈ S ∪ T := by
    rcases u with ⟨i, x⟩
    rcases v with ⟨j, y⟩
    change j = 1 at hv
    subst j
    rcases hu with ⟨hi, a, haA, ha⟩ | ⟨hi, a, haA, ha⟩
    · change i = 2 at hi
      subst i
      have hx : y + a = x := (eq_sub_iff_add_eq.mp ha)
      apply Or.inl
      refine ⟨(y, ⟨a, haA⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change G.Adj (2, y + a) (1, y)
        rwa [hx]
      · simp [f, hx]
    · change i = 0 at hi
      subst i
      have hx : y - a = x := sub_eq_iff_eq_add.mpr ha
      apply Or.inr
      refine ⟨(y, ⟨a, haA⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · change G.Adj (0, y - a) (1, y)
        rwa [hx]
      · simp [g, hx]
  have hedge : G.edgeSet = S ∪ T := by
    ext e
    refine Sym2.inductionOn e ?_
    intro u v
    constructor
    · intro he
      have h : G.Adj u v := he
      have hamb := hle h
      rw [cyclicGraph, SimpleGraph.fromRel_adj] at hamb
      rcases hamb.2 with ⟨hv, hu⟩ | ⟨hu, hv⟩
      · exact horient u v h hv hu
      · simpa only [Sym2.eq_swap] using horient v u h.symm hu hv
    · rintro (⟨⟨x, a⟩, hx, he⟩ | ⟨⟨x, a⟩, hx, he⟩)
      · rw [← he]
        exact (Finset.mem_filter.mp hx).2
      · rw [← he]
        exact (Finset.mem_filter.mp hx).2
  rw [hedge, Set.ncard_union_eq hdisj]
  dsimp only [S, T]
  rw [Set.ncard_image_of_injective _ hf, Set.ncard_image_of_injective _ hg,
    Set.ncard_coe_finset, Set.ncard_coe_finset, Nat.cast_add]
  unfold U L
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter,
    ← Finset.sum_add_distrib, Fintype.sum_prod_type]

end CyclicIncidences

open CyclicIncidences

theorem OMA.solution : OMA.R_mo_508336_R2_H2_R1.H1 := by
  classical
  intro N _ A G hle hfree
  let U (x : ZMod N) (a : ↥A) := G.Adj (2, x + a.val) (1, x)
  let L (x : ZMod N) (a : ↥A) := G.Adj (0, x - a.val) (1, x)
  refine ⟨fun x a => if U x a then 1 else 0, fun x a => if L x a then 1 else 0,
    ?_, CyclicIncidences.count hle, ?_⟩
  · intro x a
    change ((_ : ℝ) = 0 ∨ _ = 1) ∧ ((_ : ℝ) = 0 ∨ _ = 1)
    dsimp only
    constructor <;> split <;> simp
  intro x y a b hab hy
  have hxy : x ≠ y := by
    intro he
    apply hab
    apply Subtype.ext
    have e : x = x + a.val - b.val := he.trans hy
    linear_combination -e
  have hu : y + b.val = x + a.val := by rw [hy, sub_add_cancel]
  have hl : y - a.val = x - b.val := by rw [hy]; abel
  have excl (h₁ : U x a) (h₂ : L x b) (h₃ : U y b) (h₄ : L y a) : False := by
    unfold U at h₁ h₃
    unfold L at h₂ h₄
    rw [hu] at h₃
    rw [hl] at h₄
    exact four_cycle h₁ h₂.symm h₄ h₃.symm (by simp) (by simp [hxy]) hfree
  dsimp only
  split_ifs with h₁ h₂ h₃ h₄
  · exact (excl h₁ h₂ h₃ h₄).elim
  all_goals norm_num

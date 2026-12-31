import OMAReductions.R_arxiv_2309_16252_R5
namespace PerfectDiagonal
open Function MatrixGroups

/-- A generating set of cardinality at most d gives an epimorphism from the d-generator free group. -/
theorem free_cover {G : Type*} [Group G] {d : ℕ} {s : Finset G} (hs : s.card ≤ d)
    (hg : Subgroup.closure (s : Set G) = ⊤) : ∃ f : FreeGroup (Fin d) →* G, Surjective f := by
  classical
  let e := s.equivFin
  let a (i : Fin d) : G := if h : i.val < s.card then (e.symm ⟨i.val,h⟩).val else 1
  refine ⟨FreeGroup.lift a, FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr ?_⟩
  apply top_unique
  rw [← hg]
  apply Subgroup.closure_mono
  intro x hx
  let j := e ⟨x,hx⟩
  exact ⟨⟨j.val,lt_of_lt_of_le j.isLt hs⟩, by simp [a,j,e]⟩

end PerfectDiagonal
open scoped MatrixGroups

namespace PerfectDiagonal
theorem psl_simple (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : IsSimpleGroup PSL(2, ZMod p) :=
  Matrix.ProjectiveSpecialLinearGroup.rank_two_simple (by rw [Nat.card_zmod]; omega)

theorem psl_perfect (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) : Group.IsPerfect PSL(2, ZMod p) := by
  refine ⟨SL2Simple.PSL_commutator_eq_top ⟨2, ?_, ?_⟩⟩
  · intro h
    have hval := congrArg ZMod.val h
    change (2 : ZMod p).val = (0 : ZMod p).val at hval
    rw [ZMod.val_ofNat_of_lt (n := p) (a := 2) (by omega), ZMod.val_zero] at hval
    exact (by decide : (2 : ℕ) ≠ 0) hval
  · have hpow : (2 : ZMod p) ^ 2 = 4 := by norm_num
    rw [hpow]
    intro h
    have hval := congrArg ZMod.val h
    change (4 : ZMod p).val = (1 : ZMod p).val at hval
    rw [ZMod.val_ofNat_of_lt (n := p) (a := 4) (by omega), ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (show 1 < p by omega)] at hval
    exact (by decide : (4 : ℕ) ≠ 1) hval

end PerfectDiagonal
namespace PerfectDiagonal

private theorem commutator_eq_top_of_separating_kernels {ι G S : Type*}
    [Finite ι] [Group G] [Group S] [IsSimpleGroup S]
    (hS : commutator S = ⊤) (f : ι → G →* S) (hf : ∀ i, Function.Surjective (f i))
    (N₀ : Subgroup G) [N₀.Normal]
    (hbase : ∀ x : G, ∃ y ∈ commutator G, y⁻¹ * x ∈ N₀)
    (hsep : ∀ z ∈ N₀, (∀ i, f i z = 1) → z = 1) : commutator G = ⊤ := by
  classical
  let := Fintype.ofFinite ι
  rw [Subgroup.eq_top_iff']
  intro x
  have matchCoords (t : Finset ι) :
      ∃ y ∈ commutator G, y⁻¹ * x ∈ N₀ ∧ ∀ j ∈ t, f j (y⁻¹ * x) = 1 := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨y, hy, hy₀⟩ := hbase x
      exact ⟨y, hy, hy₀, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨y, hy, hy₀, hyt⟩ := ih
      let N : Subgroup G := N₀ ⊓ ⨅ j : t, (f j).ker
      have memN (z : G) : z ∈ N ↔ z ∈ N₀ ∧ ∀ j ∈ t, f j z = 1 := by
        change z ∈ N₀ ⊓ (⨅ j : t, (f j).ker) ↔ _
        simp only [Subgroup.mem_inf, Subgroup.mem_iInf, MonoidHom.mem_ker]
        exact and_congr_right fun _ => ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.property⟩
      have hN : N.Normal := by
        let : (⨅ j : t, (f j).ker).Normal := Subgroup.normal_iInf_normal fun j : t =>
          MonoidHom.normal_ker (f j)
        exact Subgroup.normal_inf_normal _ _
      have hdiff : y⁻¹ * x ∈ N := (memN _).mpr ⟨hy₀, hyt⟩
      rcases (hN.map (f i) (hf i)).eq_bot_or_eq_top with hbot | htop
      · have hm := Subgroup.mem_map_of_mem (f i) hdiff
        rw [hbot, Subgroup.mem_bot] at hm
        exact ⟨y, hy, hy₀, fun j hj => (Finset.mem_insert.mp hj).elim (· ▸ hm) (hyt j)⟩
      · have hmap : (⁅N, N⁆).map (f i) = ⊤ := by
          rw [Subgroup.map_commutator, htop, ← commutator_def, hS]
        have himage : f i (y⁻¹ * x) ∈ (⁅N, N⁆).map (f i) :=
          hmap.symm ▸ Subgroup.mem_top _
        obtain ⟨z, hz, hzi⟩ := Subgroup.mem_map.mp himage
        have hz' : z ∈ commutator G := Subgroup.commutator_mono le_top le_top hz
        have hcorrected : (y * z)⁻¹ * x ∈ N := by
          simpa [mul_assoc] using N.mul_mem (N.inv_mem (Subgroup.commutator_le_self N hz)) hdiff
        obtain ⟨h₀, ht⟩ := (memN _).mp hcorrected
        refine ⟨y * z, (commutator G).mul_mem hy hz', h₀, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · rw [mul_inv_rev, mul_assoc, map_mul, map_inv, hzi, inv_mul_cancel]
        · exact ht j hj
  obtain ⟨y, hy, hy₀, hyx⟩ := matchCoords Finset.univ
  have h := hsep (y⁻¹ * x) hy₀ (fun i => hyx i (Finset.mem_univ i))
  have hy_eq : y = x := by
    calc
      y = y * (y⁻¹ * x) := by rw [h, mul_one]
      _ = x := by simp
  exact hy_eq ▸ hy

/-- A perfect quotient and finitely many perfect simple quotients give a perfect group if their
quotient maps jointly separate elements. -/
theorem commutator_eq_top_of_separating_surjections {ι G H S : Type*}
    [Finite ι] [Group G] [Group H] [Group S] [IsSimpleGroup S]
    (hH : commutator H = ⊤) (hS : commutator S = ⊤)
    (g : G →* H) (hg : Function.Surjective g)
    (f : ι → G →* S) (hf : ∀ i, Function.Surjective (f i))
    (hinj : Function.Injective (fun x : G => (g x, fun i => f i x))) : commutator G = ⊤ := by
  have hmap : (commutator G).map g = ⊤ := by
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hg,
      ← commutator_def, hH]
  apply commutator_eq_top_of_separating_kernels hS f hf g.ker
  · intro x
    have hx : g x ∈ (commutator G).map g := hmap.symm ▸ Subgroup.mem_top _
    obtain ⟨y, hy, hgy⟩ := Subgroup.mem_map.mp hx
    exact ⟨y, hy, by simp [MonoidHom.mem_ker, hgy]⟩
  · intro z hz hfz
    apply hinj
    exact Prod.ext (by simpa using MonoidHom.mem_ker.mp hz) (funext fun i => by simpa using hfz i)

end PerfectDiagonal
namespace PerfectDiagonal

universe u v

/-- The surjective homomorphisms from the free group on `d` generators to `S`. -/
abbrev DiagonalIndex (d : ℕ) (S : Type u) [Group S] :=
  {f : FreeGroup (Fin d) →* S // Function.Surjective f}

instance (d : ℕ) (S : Type u) [Group S] [Finite S] : Finite (DiagonalIndex d S) := by
  let : Finite (FreeGroup (Fin d) →* S) := Finite.of_equiv (Fin d → S) FreeGroup.lift
  infer_instance

/-- Simultaneous evaluation at all surjections to `S`. -/
def diagonalEval (d : ℕ) (S : Type u) [Group S] :
    FreeGroup (Fin d) →* (DiagonalIndex d S → S) :=
  MonoidHom.pi fun i => i.val

theorem diagonalEval_coordinate_surjective {d : ℕ} {S : Type u} [Group S]
    (i : DiagonalIndex d S) :
    Function.Surjective (fun x : FreeGroup (Fin d) => diagonalEval d S x i) :=
  i.property
end PerfectDiagonal
namespace PerfectDiagonal

universe u v

/-- Every marked finite perfect group admits a marked finite perfect cover through which
all surjections to a fixed finite perfect simple group factor. -/
theorem marked_perfect_cofinal {d : ℕ} {H : Type u} {S : Type v}
    [Group H] [Finite H] [Group S] [Finite S] [IsSimpleGroup S]
    (hH : commutator H = ⊤) (hS : commutator S = ⊤)
    (f : FreeGroup (Fin d) →* H) (hf : Function.Surjective f) :
    ∃ (K : Type (max u v)) (_ : Group K) (_ : Finite K),
      commutator K = ⊤ ∧
      (∃ s : Finset K, s.card ≤ d ∧ Subgroup.closure (s : Set K) = ⊤) ∧
      ∃ q : FreeGroup (Fin d) →* K, Function.Surjective q ∧
        (∀ e : FreeGroup (Fin d) →* S, Function.Surjective e →
          ∃ t : K →* S, e = t.comp q) ∧
        ∃ r : K →* H, Function.Surjective r ∧ r.comp q = f := by
  classical
  let p := f.prod (diagonalEval d S)
  let q : FreeGroup (Fin d) →* p.range := p.rangeRestrict
  have hq : Function.Surjective q := p.rangeRestrict_surjective
  let r : p.range →* H := (MonoidHom.fst H (DiagonalIndex d S → S)).comp p.range.subtype
  have hr : Function.Surjective r := by
    intro h
    obtain ⟨x, hx⟩ := hf h
    exact ⟨q x, hx⟩
  let coord (i : DiagonalIndex d S) : p.range →* S :=
    ((Pi.evalMonoidHom (fun _ : DiagonalIndex d S => S) i).comp
      (MonoidHom.snd H (DiagonalIndex d S → S))).comp p.range.subtype
  have hcoord (i : DiagonalIndex d S) : Function.Surjective (coord i) := by
    intro s
    obtain ⟨x, hx⟩ := diagonalEval_coordinate_surjective i s
    exact ⟨q x, hx⟩
  have hperfect : commutator p.range = ⊤ :=
    commutator_eq_top_of_separating_surjections hH hS r hr coord hcoord
      (fun _ _ h => Subtype.ext h)
  refine ⟨p.range, inferInstance, inferInstance, hperfect, ?_, q, hq, ?_, r, hr, rfl⟩
  · let gen : Fin d → p.range := q ∘ FreeGroup.of
    refine ⟨Finset.univ.image gen, ?_, ?_⟩
    · simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := gen)
    · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
      change Subgroup.closure (Set.range (q ∘ FreeGroup.of)) = ⊤
      rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of]
      exact Subgroup.map_top_of_surjective q hq
  · exact fun e he => ⟨coord ⟨e, he⟩, rfl⟩

/-- A finite perfect quotient of a free group on `d` generators is covered by a finite perfect
quotient that simultaneously factors all surjections to `S`. -/
theorem perfect_cofinal {d : ℕ} {H : Type u} {S : Type v}
    [Group H] [Finite H] [Group S] [Finite S] [IsSimpleGroup S]
    (hH : commutator H = ⊤) (hS : commutator S = ⊤)
    (f : FreeGroup (Fin d) →* H) (hf : Function.Surjective f) :
    ∃ (K : Type (max u v)) (_ : Group K) (_ : Finite K),
      commutator K = ⊤ ∧
      ∃ q : FreeGroup (Fin d) →* K, Function.Surjective q ∧
        (∀ e : FreeGroup (Fin d) →* S, Function.Surjective e →
          ∃ t : K →* S, e = t.comp q) ∧
        ∃ r : K →* H, Function.Surjective r := by
  obtain ⟨K, gK, finiteK, hK, _, q, hq, hfactor, r, hr, _⟩ := marked_perfect_cofinal hH hS f hf
  exact ⟨K, gK, finiteK, hK, q, hq, hfactor, r, hr⟩

end PerfectDiagonal
open PerfectDiagonal MatrixGroups
theorem OMA.solution : OMA.R_arxiv_2309_16252_R5.H1 := by
  intro d H _ _ hH hs
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨s, hsize, hgen⟩ := hs
  obtain ⟨f, hf⟩ := free_cover hsize hgen
  let S := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod 5)
  letI : IsSimpleGroup S := psl_simple 5 (by decide)
  exact perfect_cofinal hH (psl_perfect 5 (by decide)).commutator_eq_top f hf

import OMAStatements.S_mo_252506
import Mathlib
open OMA.S_mo_252506 Set Filter
open scoped Topology Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_252506.main := by
  have cx : Continuous (fun a : G => a.1) := @continuous_fst ℝ (ℝ × ℝ) _ _
  have cm : IsTopologicalGroup G := by
    letI : ContinuousMul G := ⟨by
      change Continuous (fun p : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (p.1.1 + p.2.1 + p.1.2.2 * p.2.2.1, p.1.2.1 + p.2.2.1, p.1.2.2 + p.2.2.2))
      fun_prop⟩
    letI : ContinuousInv G := ⟨by
      change Continuous (fun a : ℝ × ℝ × ℝ => (-a.1 + a.2.2 * a.2.1, -a.2.1, -a.2.2))
      fun_prop⟩
    exact {}
  refine ⟨cm, inferInstanceAs (LocallyCompactSpace (ℝ × ℝ × ℝ)), inferInstanceAs (T2Space (ℝ × ℝ × ℝ)), ?_, ?_, ?_⟩
  · exact (isClosed_eq cx continuous_const).inter (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const)
  · intro z hz
    change ¬ (z.1 = 0 ∧ z.2.1 = 0) at hz
    let P (a : G) := if z.2.1 = 0 then a.1 else a.2.1
    have cp : Continuous P := by
      unfold P; split_ifs
      · exact cx
      · exact continuous_fst.comp continuous_snd
    have ne : P 1 ≠ P z := by
      change (if z.2.1 = 0 then (0:ℝ) else 0) ≠ _
      unfold P
      split_ifs <;> grind
    refine ⟨{a : G | P a ≠ P z}, (isClosed_eq cp continuous_const).isOpen_compl.mem_nhds ne,?_⟩
    rintro ⟨_,⟨l,⟨hl,hl'⟩,u,hu,rfl⟩,r,⟨hr,hr'⟩,e⟩
    have ey := congrArg (fun a : G => a.2.1) e
    change l.2.1 + u.2.1 + r.2.1 = z.2.1 at ey
    simp only [hl',hr',zero_add,add_zero] at ey
    apply hu
    unfold P
    split_ifs with hy
    · have ex := congrArg (fun a : G => a.1) e
      change l.1 + u.1 + l.2.2 * u.2.1 + r.1 + (l.2.2 + u.2.2) * r.2.1 = z.1 at ex
      simpa [hl,hr,hr',ey,hy] using ex
    · exact ey
  · intro hs
    obtain ⟨U,hU,hsub⟩ := hs {a : G | a.1 < 1} ((isOpen_lt cx continuous_const).mem_nhds (by change (0:ℝ) < 1; norm_num))
    have cf : Continuous (fun y : ℝ => ((0,y,0) : G)) := by
      change Continuous (fun y : ℝ => ((0:ℝ),y,(0:ℝ)))
      fun_prop
    have hn : (fun y : ℝ => ((0,y,0) : G)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := cf.continuousAt.preimage_mem_nhds hU
    obtain ⟨y,hu,hy⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds hn)
      (self_mem_nhdsWithin (s := Set.Ioi (0:ℝ))))
    have hpos : 0 < y := hy
    let l : G := (0,0,y⁻¹)
    let u : G := (0,y,0)
    have hl : l ∈ H := by exact ⟨rfl,rfl⟩
    obtain ⟨v,hv,r,hr,e⟩ := hsub (show l*u*(1:G) ∈ (H : Set G)*U*H from ⟨_,⟨l,hl,u,hu,rfl⟩,1,H.one_mem,rfl⟩)
    change r.1 = 0 ∧ r.2.1 = 0 at hr
    have ex := congrArg (fun a : G => a.1) e
    change v.1 + r.1 + v.2.2 * r.2.1 = (0 + 0 + y⁻¹ * y) + 0 + (y⁻¹ + 0) * 0 at ex
    have hvx : v.1 = 1 := by simpa [hr.1,hr.2,ne_of_gt hpos] using ex
    exact (not_lt_of_ge hvx.ge) hv

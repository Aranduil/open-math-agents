import OMAReductions.R_mo_93454_R1
import Mathlib

-- Step mo-93454.R1.H1: hypothesis H1 of reduction mo-93454.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

section
open OMA.S_mo_93454 Complex

namespace OMA.AuxStep

abbrev N := fun _ : Fin 1 => 2

def idx (i j : Fin 2) : Fin 2 → MultiIdx N := ![fun _ => i, fun _ => j]

lemma bij : Function.Bijective fun p : Fin 2 × Fin 2 => idx p.1 p.2 := by decide

def M (i j : Fin 2) : SymPower N 2 →ₗ[ℂ] ℂ :=
  (LinearMap.proj (idx i j)).comp (SymPower N 2).subtype

lemma swp (v : SymPower N 2) : M 1 0 v = M 0 1 v :=
  (congrArg v.1 (by decide : idx 1 0 = fun k => idx 0 1 (Equiv.swap 0 1 k))).trans
    (congrFun (v.2 (Equiv.swap 0 1)) _)

lemma uniq {u v : SymPower N 2} (h : ∀ i j, M i j u = M i j v) : u = v :=
  Subtype.ext <| funext <| bij.2.forall.2 fun _ => h _ _

noncomputable def run (g : SU 2) (v : SymPower N 2) := symRep N 2 (fun _ => g) v

lemma act (g : SU 2) (v : SymPower N 2) (i j : Fin 2) :
    M i j (run g v) = ∑ k, ∑ l, g.1.1 i k * g.1.1 j l * M k l v := by
  change ∑ b : Fin 2 → MultiIdx N, (∏ k, ∏ l, g.1.1 (idx i j k l) (b k l)) * v.1 b = _
  rw [← Fintype.sum_bijective _ bij (M := ℂ) _ _ fun _ => rfl]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_two, Fin.prod_univ_one]
  rfl

noncomputable def mat (a b : ℂ) (h : a * star a + b * star b = 1) : SU 2 :=
  ⟨⟨!![a,b; -star b,star a], Matrix.mem_unitaryGroup_iff.2 (by
    rw [Matrix.eta_fin_two (star _), Matrix.mul_fin_two, Matrix.one_fin_two]
    simpa [mul_comm, add_comm] using h)⟩,
    (Matrix.det_fin_two_of _ _ _ _).trans (by simpa using h)⟩

noncomputable def R := mat ((1+I)/2) ((1+I)/2) (by norm_num [Complex.ext_iff])
noncomputable def T := mat ((1+I)/2) ((1-I)/2) (by norm_num [Complex.ext_iff])

end OMA.AuxStep

open OMA.AuxStep

theorem OMA.solution : OMA.R_mo_93454_R1.H1 := by
  change IsIrreducibleRep (symRep N 2)
  refine ⟨⟨⟨fun _ => 1, fun _ => rfl⟩, 0, fun h => one_ne_zero (α := ℂ) (congrArg (M 0 0) h)⟩,
    fun W h => or_iff_not_imp_left.2 fun hW => eq_top_iff.2 fun u _ => ?_⟩
  have inv (g : SU 2) (v) (hv : v ∈ W) : run g v ∈ W := h _ v hv
  obtain ⟨v, hv, hn⟩ : ∃ v ∈ W, M 0 1 v ≠ 0 := by
    by_contra! hy
    refine hW ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    have a := hy _ (inv R v hv)
    have b := hy _ (inv T v hv)
    simp [act, R, T, mat, swp, hy v hv] at a b
    ring_nf at a b
    simp at a b
    refine uniq fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [swp, hy v hv]
    · linear_combination (norm := (ring_nf; simp)) -a + I * b
    · linear_combination (norm := (ring_nf; simp)) a + I * b
  let w := v + run (mat I 0 (by simp)) v
  have hw : w ∈ W := W.add_mem hv (inv _ v hv)
  have e : (2 * M 0 1 v) • u = M 0 1 u • w + ((M 0 0 u - M 1 1 u) / 2) • run T w
      + (-I * (M 0 0 u + M 1 1 u) / 2) • run R w := by
    refine uniq fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [w, act, R, T, mat, swp] <;> ring_nf <;> simp <;> ring
  exact (W.smul_mem_iff (mul_ne_zero two_ne_zero hn)).1 (e ▸ W.add_mem
    (W.add_mem (W.smul_mem _ hw) (W.smul_mem _ (inv _ _ hw))) (W.smul_mem _ (inv _ _ hw)))

end

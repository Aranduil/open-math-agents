import OMAReductions.R_wpc_generalized_ramanujan_R3
import Mathlib

/-!
# Reconstructing compact-type traces from scalar tests

Credit to @mjkang-estrella (Codex, gpt-6.3-astra).
First apply finite interpolation to point evaluations of the independent
family of cusp forms. This recovers the character of the compact type.
Apply the same interpolation to the separating probes on the cusp span
to recover the entries of each projected column, then sum the diagonal.
-/
open Finset MeasureTheory OMA.S_wpc_generalized_ramanujan
open scoped Classical Topology
namespace TraceRecovery

theorem columns {d : ℕ} {X Y : Type} (v : Fin d → Y → ℂ)
    (li : LinearIndependent ℂ v) (A : X → Matrix (Fin d) (Fin d) ℂ)
    (W : Submodule ℂ (X → ℂ))
    (test : ∀ j y, (fun x => ∑ i, A x i j * v i y) ∈ W) :
    (fun x => (A x).trace) ∈ W := by
  have col (j : Fin d) (w : Fin d → ℂ) : (fun x => ∑ i, A x i j * w i) ∈ W := by
    have h : w ∈ Submodule.span ℂ (Set.range (flip v)) := by
      rw [span_flip_eq_top_iff_linearIndependent.mpr li]
      exact Submodule.mem_top
    induction h using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨y,rfl⟩ := hu
      exact test j y
    | zero => simp only [Pi.zero_apply,mul_zero,sum_const_zero]; exact W.zero_mem
    | add u v _ _ hu hv =>
      simp only [Pi.add_apply,mul_add,sum_add_distrib]
      exact W.add_mem hu hv
    | smul c u _ hu =>
      have eq : (fun x => ∑ i, A x i j * (c • u) i) =
          c • (fun x => ∑ i, A x i j * u i) := by
        ext x
        simp only [Pi.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [eq]
      exact W.smul_mem c hu
  have diag (j : Fin d) : (fun x => A x j j) ∈ W := by
    simpa using col j (fun i => if i = j then 1 else 0)
  have eq : (fun x => (A x).trace) = ∑ j, fun x => A x j j := by
    ext x
    simp [Matrix.trace]
  rw [eq]
  exact W.sum_mem fun j _ => diag j

theorem probes {d : ℕ} {X : Type} (f : Fin d → X → ℂ)
    (li : LinearIndependent ℂ f) (S : Set (X → ℂ)) (hf : ∀ i, f i ∈ S)
    (L : Set (Module.Dual ℂ (X → ℂ)))
    (sep : ∀ h ∈ Submodule.span ℂ S, (∀ l ∈ L, l h = 0) → h = 0) :
    LinearIndependent ℂ (fun i (l : L) => l.val (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  apply Fintype.linearIndependent_iff.mp li a
  apply sep
  · exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (hf i))
  · intro l hl
    have eq := congrFun ha (⟨l,hl⟩ : L)
    simpa only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using eq

end TraceRecovery

open TraceRecovery

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_wpc_generalized_ramanujan_R3.H4 := by
  intro K _ _ n ω F _ _ E Kmax slab tests
  let : MeasurableSpace (Matrix (Fin n) (Fin n) F) := borel _
  obtain ⟨L,sep,scalar⟩ := tests
  intro d f cusp li ρ act Φ proj μ hm ε pos
  let W := Submodule.span ℂ {a : Matrix (Fin n) (Fin n) F → ℂ |
    ∃ (ψ : GLA K n → ℂ) (y : GLA K n), IsUnitaryCuspForm ψ ω ∧
      ∀ k ∈ Kmax, a k = ψ (y * toGL (E k))}
  have char : (fun k => (ρ k).trace) ∈ W :=
    columns f li ρ W fun j y =>
      Submodule.subset_span ⟨f j,y,cusp j,fun k hk => (act k hk j y).symm⟩
  let p := ENNReal.ofReal (2+ε)
  let V : Submodule ℂ (Matrix (Fin n) (Fin n) F → ℂ) :=
    { carrier := {a | MemLp a p (μ.restrict slab)}
      zero_mem' := MemLp.zero
      add_mem' := fun a b => MemLp.add a b
      smul_mem' := fun c _ a => MemLp.const_smul a c }
  have probe := probes f li {f : GLA K n → ℂ | IsUnitaryCuspForm f ω} cusp L sep
  have tr : MemLp (fun M => (Φ M).trace) p (μ.restrict slab) := by
    change (fun M => (Φ M).trace) ∈ V
    apply columns _ probe Φ V
    intro j l
    let B : Matrix (Fin n) (Fin n) F → GLA K n → ℂ :=
      fun M => ∑ i, Φ M i j • f i
    have q := scalar (f j) (cusp j) _ char B (by
      intro ν prob sup inv M det x
      simpa only [B,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
        proj ν prob sup inv M det j x) l.val l.property μ hm ε pos
    change MemLp _ p (μ.restrict slab)
    simpa only [B,map_sum,map_smul,smul_eq_mul] using q
  have hpos : 0 < 2 + ε := by linarith
  have h := tr.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
  simpa only [IntegrableOn,p,ENNReal.toReal_ofReal hpos.le] using h

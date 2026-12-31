import OMAStatements.S_mo_484068
import Mathlib

-- For monotone f, j p = ⋀ {q | f q ≤ q, p ≤ q} is the least f-closed element above p, so j is
-- monotone, inflationary and idempotent, f ≤ j, and j ≤ i for every nucleus i above f. The
-- hypothesis f (p ⊓ q) ⊓ q = f p ⊓ q gives j a ⊓ b ≤ j (a ⊓ b): the element b ⇨ j (a ⊓ b) is
-- f-closed and lies above a. Applying it twice, j a ⊓ j b ≤ j (j (a ⊓ b)) = j (a ⊓ b), so j
-- preserves meets. In Prop every q is ⊤ or ⊥, so the hypothesis always holds and the infimum is
-- the displayed formula.

namespace OMA.Proof_mo_484068

section

variable {L : Type*} [Order.Frame L] (f : L → L)

/-- The closure of `p` under the prenucleus `f`. -/
def cl (p : L) : L := sInf {q | f q ≤ q ∧ p ≤ q}

variable {f}

theorem le_cl (p : L) : p ≤ cl f p := le_sInf fun _ hq => hq.2

theorem cl_le {p q : L} (hq : f q ≤ q) (hpq : p ≤ q) : cl f p ≤ q := sInf_le ⟨hq, hpq⟩

theorem cl_mono {p q : L} (h : p ≤ q) : cl f p ≤ cl f q :=
  le_sInf fun _ hr => sInf_le ⟨hr.1, h.trans hr.2⟩

theorem f_cl (hf : Monotone f) (p : L) : f (cl f p) ≤ cl f p :=
  le_sInf fun _ hr => (hf (sInf_le hr)).trans hr.1

def J (hf : Monotone f) (hc : ∀ p q, f (p ⊓ q) ⊓ q = f p ⊓ q) : Nucleus L where
  toFun := cl f
  map_inf' a b := by
    refine le_antisymm (le_inf (cl_mono inf_le_left) (cl_mono inf_le_right)) ?_
    have step {u v w : L} (hw : f w ≤ w) (h : u ⊓ v ≤ w) : cl f u ⊓ v ≤ w := by
      apply le_himp_iff.mp
      refine cl_le ?_ (le_himp_iff.mpr h)
      rw [le_himp_iff,← hc]
      exact inf_le_left.trans ((hf himp_inf_le).trans hw)
    apply step (f_cl hf _)
    rw [inf_comm]
    apply step (f_cl hf _)
    rw [inf_comm]
    exact le_cl _
  idempotent' x := cl_le (f_cl hf x) le_rfl
  le_apply' x := le_cl x

theorem J_least (hf : Monotone f) (hc : ∀ p q, f (p ⊓ q) ⊓ q = f p ⊓ q) :
    IsLeast {i : Nucleus L | ∀ p, f p ≤ i p} (J hf hc) := by
  refine ⟨fun p => (hf (le_cl p)).trans (f_cl hf p), fun i hi => ?_⟩
  rw [← Nucleus.coe_le_coe]
  intro p
  exact cl_le ((hi (i p)).trans (i.idempotent' p)) (i.le_apply' p)

end

theorem prop_cond (f : Prop → Prop) (_hf : Monotone f) : ∀ p q, f (p ⊓ q) ⊓ q = f p ⊓ q := by
  intro p q
  by_cases hq : q
  · simp [hq]
  · simp [hq]

end OMA.Proof_mo_484068

open OMA.Proof_mo_484068 in
theorem OMA.solution : type_of% @OMA.S_mo_484068.main := by
  refine ⟨fun f hf => ?_, fun L _ f hf hc => ⟨J hf hc, fun p => rfl, J_least hf hc⟩⟩
  refine ⟨J hf (prop_cond f hf), fun p => ?_, J_least hf (prop_cond f hf)⟩
  change cl f p ↔ _
  unfold cl
  simp only [sInf_Prop_eq, Set.mem_ofPred_eq, le_Prop_eq]


import OMAStatements.S_mo_316238
import Mathlib

-- Source: https://mathoverflow.net/questions/316238
-- Source: Zhen Lin Low, Universes for category theory, Proposition 1.14, https://arxiv.org/abs/1304.5227
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52db821c1739c63e6fe462024dc523af949a5b70/proofs/mo-316238.lean
open CategoryTheory OMA.S_mo_316238
universe u

section
variable {U : Z.{u}} (h : UniverseClosed U)
include h

private theorem pairU {a b : Z} (ha : a ∈ U) (hb : b ∈ U) : a.pair b ∈ U :=
  h.doubleton (by simpa using h.doubleton ha ha) (h.doubleton ha hb)

variable {I : Type u} (e : I ↪ Z) (he : ZFSet.range e ∈ U) (f : I → Z) (hf : ∀ i, f i ∈ U)
include he hf

private theorem ranges : ZFSet.range f ∈ U := by
  convert h.unions e (fun i => ({f i} : Z)) he (fun i => by simpa using h.doubleton (hf i) (hf i)) using 1
  ext z
  simp [ZFSet.mem_range, eq_comm]

private theorem graphU : graph e f ∈ U :=
  ranges h e he _ (fun i => pairU h (h.trans (ZFSet.mem_range_self i) he) (hf i))
end

private theorem graphInj {I : Type u} (e : I ↪ Z.{u}) {f g : I → Z} (h : graph e f = graph e g) (i : I) : f i = g i := by
  have hm : (e i).pair (f i) ∈ graph e f := ZFSet.mem_range.mpr ⟨i,rfl⟩
  rw [h] at hm
  obtain ⟨j,hj⟩ := ZFSet.mem_range.mp hm
  have hh : e j = e i ∧ g j = f i := by simpa using hj
  cases e.injective hh.1
  exact hh.2.symm

theorem OMA.solution : type_of% @OMA.S_mo_316238.main := by
  intro U h C D _ _ c d hc ha hd hm
  have arrU {X Y : D} (f : X ⟶ Y) : d.arr ⟨X,Y,f⟩ ∈ U := h.trans (ZFSet.mem_range_self f) (hm X Y)
  have obU (F : C ⥤ D) : objCode c d F ∈ U := pairU h (graphU h c.obj hc _ (fun _ => hd _)) (graphU h c.arr ha _ (fun _ => arrU _))
  refine ⟨?_,obU,?_⟩
  · intro F G he
    have hh := ZFSet.pair_injective he
    -- Projecting the labelled arrow equality retains both dependent endpoints.
    have maps {a b : Arr D} (e : a = b) : HEq a.2.2 b.2.2 := by cases e; rfl
    refine CategoryTheory.Functor.hext (fun X => d.obj.injective (graphInj c.obj hh.1 X)) ?_
    intro X Y f
    exact maps (d.arr.injective (graphInj c.arr hh.2 ⟨X,Y,f⟩))
  · intro F G
    let e : (F ⟶ G) ↪ Z := ⟨fun t => graph c.obj (fun X => d.arr ⟨_,_,t.app X⟩), by
          intro s t he
          apply NatTrans.ext
          funext X
          simpa using d.arr.injective (graphInj c.obj he X)⟩
    refine ⟨?_,?_⟩
    · intro s t he
      exact e.injective (ZFSet.pair_injective (ZFSet.pair_injective he).2).2
    · let H (X : C) := ZFSet.range (fun f : F.obj X ⟶ G.obj X => (c.obj X).pair (d.arr ⟨_,_,f⟩))
      have hH (X : C) : H X ∈ U := by
        let k : (F.obj X ⟶ G.obj X) ↪ Z := ⟨fun f => d.arr ⟨_,_,f⟩, by intro a b hab; simpa using d.arr.injective hab⟩
        exact ranges h k (hm _ _) _ (fun f => pairU h (h.trans (ZFSet.mem_range_self X) hc) (arrU f))
      have he : ZFSet.range e ∈ U := by
        refine h.trans (ZFSet.mem_powerset.mpr ?_) (h.power (h.power (h.unions c.obj H hc hH)))
        intro z hz
        obtain ⟨t,rfl⟩ := ZFSet.mem_range.mp hz
        apply ZFSet.mem_powerset.mpr
        intro v hv
        obtain ⟨X,rfl⟩ := ZFSet.mem_range.mp hv
        exact ZFSet.mem_iUnion.mpr ⟨X,ZFSet.mem_range.mpr ⟨t.app X,rfl⟩⟩
      exact ranges h e he _ (fun t => pairU h (obU F) (pairU h (obU G) (h.trans (ZFSet.mem_range_self t) he)))

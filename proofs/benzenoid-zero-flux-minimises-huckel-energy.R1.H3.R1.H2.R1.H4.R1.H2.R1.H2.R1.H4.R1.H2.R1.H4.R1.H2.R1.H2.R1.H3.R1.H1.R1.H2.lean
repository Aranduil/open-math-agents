import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib
/-!
Exact physical Hückel-energy comparison, four-center closed paths.
Credit: @nlhoahiep (problem), the merged reduction authors, @SirMacke's
public alternate source for identifying the earlier Lieb–Loss result and
two elementary Hermitian connection lemmas, @yhay81 for the previously
merged four-cell analytic framework, @damred (this proof).
Previously merged catacondensed proof da5a685f45c503ac9cbaecb17279c101bb1cbfee
supplies explicitly credited triangular-grid and finite Coulson helpers.
The actual component proofs have independent exact positive kernel receipts;
the newly assembled whole source requires separate official acceptance.
-/

section
namespace Astra2.BenzenoidCoreCombinatorics
open scoped SimpleGraph

                                                                      
theorem common_terminal_forces_full {V : Type*} [DecidableEq V]
    (H A B C : Finset V) (ha : A⊆H) (hb : B⊆H)
    (hA : (A∩C).card=2) (hB : (B∩C).card=2)
    (hAB : (A∩B).card≤1) (hC : C.card=3) : C⊆H := by
  have hi : (A∩C)∩(B∩C)⊆A∩B := by
    intro z hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1,
      (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1⟩
  have hile := Finset.card_le_card hi
  have hsub : (A∩C)∪(B∩C)⊆C := by
    intro z hz
    exact (Finset.mem_union.mp hz).elim (fun h=>(Finset.mem_inter.mp h).2)
      (fun h=>(Finset.mem_inter.mp h).2)
  have hc := Finset.card_union_add_card_inter (A∩C) (B∩C)
  have hEq : (A∩C)∪(B∩C)=C := Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [←hEq]
  intro z hz
  exact (Finset.mem_union.mp hz).elim (fun h=>ha (Finset.mem_inter.mp h).1)
    (fun h=>hb (Finset.mem_inter.mp h).1)

                                                                   
                                                                 
                                                                   
                                           
end Astra2.BenzenoidCoreCombinatorics

end

section

/-!
Public merged catacondensed H2 helper prefix, exact adapted namespace. Blob da5a685f45c503ac9cbaecb17279c101bb1cbfee; original credits retained. Direct standalone catacondensed H2 proof. Mathematical prior result: E. H. Lieb and M. Loss, Fluxes, Laplacians and Kasteleyn's theorem (1993), Theorem 5.1. Credit original problem @nlhoahiep; merged reduction authors; @SirMacke's pinned public alternate source for identifying the prior result and the two elementary Hermitian connection lemmas. The independent proof below uses exact F₂ triangular-grid filling and integration, induced tree counting, the Leibniz determinant bound, and an elementary derivative-based finite Coulson comparison. No dependence on any unmerged reduction.
-/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section

open Finset
open scoped BigOperators
namespace FluxParity
abbrev F₂ := ZMod 2
lemma add_self_zero (x : F₂) : x+x=0 := ZModModule.add_self x

noncomputable def pref (A : ℤ) (f : ℤ → F₂) (a : ℤ) : F₂ :=
  ∑ i ∈ Ico A a, f i

lemma pref_left (A : ℤ) (f : ℤ → F₂) (a : ℤ) (ha : a ≤ A) : pref A f a = 0 := by
  simp [pref, Finset.Ico_eq_empty_of_le ha]

lemma pref_step (A : ℤ) (f : ℤ → F₂) (hf : ∀ i < A, f i=0) (a : ℤ) :
    pref A f (a+1) = pref A f a + f a := by
  by_cases ha : A ≤ a
  · have hs : Ico A (a+1) = insert a (Ico A a) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [pref, hs, Finset.sum_insert (by simp), ← pref, add_comm]
  · have hlt : a < A := lt_of_not_ge ha
    rw [pref_left A f (a+1) (by omega), pref_left A f a hlt.le, hf a hlt, add_zero]

lemma shift_horizontal (A : ℤ) (h : ℤ → ℤ → F₂) (hzero : ∀ x < A, ∀ y, h x y=0)
    (a b : ℤ) :
    pref A (fun x => h x b) (a+1) + pref A (fun x => h x b) a = h a b := by
  rw [pref_step A _ (fun x hx => hzero x hx b)]
  rw [show pref A (fun x => h x b) a + h a b + pref A (fun x => h x b) a =
      (pref A (fun x => h x b) a + pref A (fun x => h x b) a) + h a b by abel,
      add_self_zero, zero_add]

lemma shift_vertical (A : ℤ) (h v : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (curl : ∀ x y, h x y+h x (y+1)=v x y+v (x+1) y)
    (a b : ℤ) :
    pref A (fun x => h x b) a + pref A (fun x => h x (b+1)) a = v a b := by
  by_cases ha : A≤a
  · induction a, ha using Int.leInduction with
    | base => simp [pref, vzero A le_rfl]
    | succ x hx ih =>
      rw [pref_step A _ (fun z hz => hzero z hz b),
        pref_step A _ (fun z hz => hzero z hz (b+1))]
      calc
        _ = (pref A (fun z => h z b) x + pref A (fun z => h z (b+1)) x) +
              (h x b + h x (b+1)) := by abel
        _ = v (x+1) b := by
          rw [ih, curl, ← add_assoc, add_self_zero, zero_add]
  · have hle : a ≤ A := le_of_lt (lt_of_not_ge ha)
    rw [pref_left A _ a hle, pref_left A _ a hle, vzero a hle, add_zero]

lemma add_swap_cancel (x y : F₂) : x + (x+y) = y := by rw [←add_assoc,add_self_zero,zero_add]

theorem triangle_potential (A : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ x < A, ∀ y, h x y=0)
    (vzero : ∀ x ≤ A, ∀ y, v x y=0)
    (up : ∀ x y, h x y+v x y+d x y=0)
    (down : ∀ x y, h x (y+1)+v (x+1) y+d x y=0) :
    ∃ p : ℤ → ℤ → F₂,
      (∀ a≤A, ∀ b, p a b=0) ∧
      (∀ a b, p (a+1) b + p a b = h a b) ∧
      (∀ a b, p a (b+1) + p a b = v a b) ∧
      (∀ a b, p (a+1) b + p a (b+1)=d a b) := by
  have solve (x y z : F₂) (H : x+y+z=0) : x+y=z := by
    calc x+y = (x+y+z)+z := by rw [add_assoc,add_self_zero,add_zero]
         _ = z := by rw [H,zero_add]
  have sq (x y : ℤ) : h x y+h x (y+1)=v x y+v (x+1) y := by
    have H := solve _ _ _ (up x y)
    have V := solve _ _ _ (down x y)
    calc
      _ = ((h x y+v x y)+(h x (y+1)+v (x+1) y)) + (v x y+v (x+1) y) := by
        calc
          _ = h x y+h x (y+1)+(v x y+v x y)+(v (x+1) y+v (x+1) y) := by
            rw [add_self_zero,add_self_zero,add_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,add_self_zero,zero_add]
  let p (a b:ℤ) := pref A (fun x=>h x b) a
  refine ⟨p, fun a ha b => pref_left A _ a ha, ?_, ?_, ?_⟩
  · exact shift_horizontal A h hzero
  · intro a b
    rw [add_comm]
    exact shift_vertical A h v hzero vzero sq a b
  · intro a b
    have H := shift_horizontal A h hzero a b
    have V := shift_vertical A h v hzero vzero sq a b
    change p (a+1) b + p a (b+1)=d a b
    change p (a+1) b + p a b = h a b at H
    change p a b + p a (b+1) = v a b at V
    calc
      _ = (p (a+1) b+p a b)+(p a b+p a (b+1)) := by
        calc
          _ = p (a+1) b + p a (b+1) + (p a b+p a b) := by rw [add_self_zero,add_zero]
          _ = _ := by abel
      _ = _ := by rw [H,V,solve _ _ _ (up a b)]

lemma eq_of_sum_zero (x y : F₂) (h : x+y=0) : x=y := by
  calc x = (x+y)+y := by rw [add_assoc,add_self_zero,add_zero]
       _ = y := by rw [h,zero_add]

theorem triangle_fill (B : ℤ) (h v d : ℤ → ℤ → F₂)
    (hzero : ∀ a b, b<B → h a b=0)
    (vzero : ∀ a b, b<B → v a b=0)
    (dzero : ∀ a b, b<B → d a b=0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → F₂,
      (∀ a b, U a b+D a (b-1)=h a b) ∧
      (∀ a b, U a b+D (a-1) b=v a b) ∧
      (∀ a b, U a b+D a b=d a b) ∧
      (∀ a, (∀ b, h a b=0 ∧ d a b=0) → (∀ b, U a b=0 ∧ D a b=0)) := by
  let H (x y : ℤ) := h y x+d y x
  let V (x y : ℤ) := v (y+1) (x-1)+d (y+1) (x-1)
  have hz : ∀ x<B, ∀ y, H x y=0 := by
    intro x hx y
    simp [H,hzero y x hx,dzero y x hx]
  have vz : ∀ x≤B, ∀ y, V x y=0 := by
    intro x hx y
    simp [V,vzero (y+1) (x-1) (by omega),dzero (y+1) (x-1) (by omega)]
  have curl (x y : ℤ) : H x y+H x (y+1)=V x y+V (x+1) y := by
    apply eq_of_sum_zero
    have e := even (y+1) x
    have e' : h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+
        d y x+d (y+1) (x-1)=0 := by
      simpa only [add_sub_cancel_right] using e
    unfold H V
    rw [add_sub_cancel_right]
    calc
      _ = (h (y+1) x+h y x+v (y+1) x+v (y+1) (x-1)+d y x+d (y+1) (x-1))+
          (d (y+1) x+d (y+1) x) := by abel
      _ = 0 := by rw [e',add_self_zero,add_zero]
  let D (a b : ℤ) := pref B (fun x=>H x a) (b+1)
  let U (a b : ℤ) := D a b + d a b
  refine ⟨U,D,?_,?_,?_,?_⟩
  · intro a b
    have H' := shift_horizontal B H hz b a
    change D a b + pref B (fun x=>H x a) b = h a b+d a b at H'
    have HD : pref B (fun x=>H x a) b = D a (b-1) := by unfold D; rw [sub_add_cancel]
    rw [HD] at H'
    change D a b+d a b+D a (b-1)=h a b
    calc
      _ = (D a b+D a (b-1))+d a b := by abel
      _ = _ := by rw [H',add_assoc,add_self_zero,add_zero]
  · intro a b
    have V' := shift_vertical B H V hz vz curl (b+1) (a-1)
    dsimp only [V] at V'
    simp only [sub_add_cancel, add_sub_cancel_right] at V'
    change D (a-1) b+D a b=v a b+d a b at V'
    change D a b+d a b+D (a-1) b=v a b
    calc
      _ = (D (a-1) b+D a b)+d a b := by abel
      _ = _ := by rw [V',add_assoc,add_self_zero,add_zero]
  · intro a b
    change D a b+d a b+D a b=d a b
    calc _ = (D a b+D a b)+d a b := by abel
         _ = _ := by rw [add_self_zero,zero_add]
  · intro a ha b
    have HD : D a b=0 := by
      unfold D H pref
      apply Finset.sum_eq_zero
      intro i hi
      rw [(ha i).1,(ha i).2,add_zero]
    exact ⟨by simp [U,HD,(ha b).2],HD⟩

end FluxParity


open Finset
open scoped BigOperators
namespace FluxHex
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool

lemma grid_neighbors (a b c d : ℤ) :
    cellGraph.Adj (a,b) (c,d) ↔
      (c,d)=(a+1,b) ∨ (c,d)=(a-1,b) ∨ (c,d)=(a,b+1) ∨
      (c,d)=(a,b-1) ∨ (c,d)=(a+1,b-1) ∨ (c,d)=(a-1,b+1) := by
  simp [cellGraph, cellAdj, Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

lemma corner_iff (c : Cell) (v : Vertex) : v ∈ corners c ↔ c ∈ cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

lemma vert_iff (H : Finset Cell) (v : Vertex) :
    v ∈ verts H ↔ ∃ c ∈ H, c ∈ cellsOf v := by
  simp [verts,corner_iff]

lemma cells_card (v : Vertex) : (cellsOf v).card=3 := by
  rcases v with ⟨a,b,s⟩
  cases s <;> (unfold cellsOf; rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
    Finset.card_singleton] <;> simp <;> omega)

lemma no_triple (H : Finset Cell)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) (v : Vertex) :
    ¬ cellsOf v ⊆ H := by
  intro hs
  have he : cellsOf v ∩ H = cellsOf v := Finset.inter_eq_left.mpr hs
  have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
  obtain ⟨c,hc⟩ := hnon
  have hv := (vert_iff H v).mpr ⟨c,hs hc,hc⟩
  have h := hcata v hv
  rw [he,cells_card] at h
  omega

def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

lemma inter_diag (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b,false) = {(a+1,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_horizontal (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a,b-1,false) = {(a,b),(a+1,b)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma inter_vertical (a b : ℤ) :
    cellsOf (a,b,true) ∩ cellsOf (a-1,b,false) = {(a,b),(a,b+1)} := by
  ext x
  rcases x with ⟨i,j⟩
  simp [cellsOf,Prod.mk.injEq] <;> omega

lemma lace_symm {u v : Vertex} (h : lace u v) : lace v u :=
  ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩

lemma lace_up (a b : ℤ) (w : Vertex) :
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false) := by
  constructor
  · intro h
    obtain ⟨hn,hc⟩ := h
    have hlt : 1<(cellsOf (a,b,true) ∩ cellsOf w).card := by omega
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    rcases w with ⟨c,d,s⟩
    cases s <;> simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
  · rintro (rfl|rfl|rfl)
    · refine ⟨by simp,?_⟩
      rw [inter_diag, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_horizontal, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega
    · refine ⟨by simp,?_⟩
      rw [inter_vertical, Finset.card_insert_of_notMem,Finset.card_singleton]
      simp <;> omega

lemma lace_down (a b : ℤ) (w : Vertex) :
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true) := by
  constructor
  · intro h
    rcases w with ⟨c,d,s⟩
    cases s
    · obtain ⟨hn,hc⟩ := h
      have hlt : 1<(cellsOf (a,b,false) ∩ cellsOf (c,d,false)).card := by omega
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hlt
      rcases x with ⟨i,j⟩
      rcases y with ⟨k,l⟩
      simp [cellsOf,Prod.mk.injEq] at hx hy hxy hn ⊢ <;> omega
    · have h' := (lace_up c d (a,b,false)).mp (lace_symm h)
      simp only [Prod.mk.injEq, and_true] at h' ⊢
      omega
  · rintro (rfl|rfl|rfl) <;> apply lace_symm
    · exact (lace_up a b _).mpr (Or.inl rfl)
    · exact (lace_up a (b+1) _).mpr (Or.inr (Or.inl (by congr <;> omega)))
    · exact (lace_up (a+1) b _).mpr (Or.inr (Or.inr (by congr <;> omega)))

end FluxHex

namespace FluxHex
open FluxParity
lemma connected_constant {V β : Type*} (G : SimpleGraph V) (c : G.Connected)
    (f : V → β) (hf : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := c.preconnected u v
  induction p with
  | nil => rfl
  | cons h p ih => exact (hf _ _ h).trans ih

lemma cell_bounds (H : Finset Cell) :
    ∃ B A : ℤ, (∀ a b, b<B → (a,b)∉H) ∧ (∀ a b, A<a → (a,b)∉H) := by
  obtain ⟨B,hB⟩ := (H.image Prod.snd).bddBelow
  obtain ⟨A,hA⟩ := (H.image Prod.fst).bddAbove
  refine ⟨B,A,?_,?_⟩
  · intro a b hb h
    exact (not_le_of_gt hb) (hB (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.snd h)))
  · intro a b ha h
    exact (not_le_of_gt ha) (hA (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst h)))


end FluxHex
end
end Astra2.BenzenoidOneInterior.Geometry
end


section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

theorem one_triangle_cut_no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w = (a₀,b₀,s))
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (hcut : d a₀ b₀ = 0)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  have bot : U a₀ b₀=0 ∧ D a₀ b₀=0 := by
    cases s
    · have hU : U a₀ b₀=0 := by
        apply Uout
        intro h
        have e := huniq (a₀,b₀,true) h
        simp at e
      have e := eD a₀ b₀
      rw [hU,zero_add,hcut] at e
      exact ⟨hU,e⟩
    · have hD : D a₀ b₀=0 := by
        apply Dout
        intro h
        have e := huniq (a₀,b₀,false) h
        simp at e
      have e := eD a₀ b₀
      rw [hD,add_zero,hcut] at e
      exact ⟨e,hD⟩
  have AU (a b : ℤ) : U a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.1
    · apply Uout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,true) hsub))
  have AD (a b : ℤ) : D a b=0 := by
    by_cases h : (a,b)=(a₀,b₀)
    · obtain ⟨ha,hb⟩ := Prod.mk.inj h
      rw [ha,hb]
      exact bot.2
    · apply Dout
      intro hsub
      exact h (congrArg (fun w : Vertex => (w.1,w.2.1)) (huniq (a,b,false) hsub))
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators
namespace FluxCycle
abbrev F₂ := ZMod 2

noncomputable def flag {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : F₂ := by
  classical
  exact if p.toSubgraph.Adj x y then 1 else 0

lemma flag_symm {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y = flag p y x := by
  classical
  unfold flag
  rw [show p.toSubgraph.Adj x y = p.toSubgraph.Adj y x from propext ⟨fun h=>h.symm,fun h=>h.symm⟩]

lemma flag_nonzero {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (x y : V) : flag p x y≠0 ↔ p.toSubgraph.Adj x y := by
  classical
  unfold flag
  split <;> simp_all

lemma cycle_neighbor_parity {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) (x : V)
    (N : Finset V) (hN : ∀ y, G.Adj x y → y∈N) :
    (∑ y ∈ N, flag p x y)=0 := by
  classical
  let T := N.filter (p.toSubgraph.Adj x)
  have he : (↑T : Set V)=p.toSubgraph.neighborSet x := by
    ext y
    simp only [T,Finset.mem_coe, Finset.mem_filter, SimpleGraph.Subgraph.mem_neighborSet]
    exact ⟨fun h=>h.2,fun h=>⟨hN y (p.toSubgraph.adj_sub h),h⟩⟩
  have hc : (T.card : F₂)=0 := by
    by_cases h : x∈p.support
    · have h' := hp.ncard_neighborSet_toSubgraph_eq_two h
      rw [←he, Set.ncard_coe_finset] at h'
      rw [h']
      decide
    · have ht : T=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro y hy
        exact h (p.mem_support_of_adj_toSubgraph (Finset.mem_filter.mp hy).2)
      simp [ht]
  unfold flag
  rw [←Finset.sum_filter]
  simpa [T] using hc

end FluxCycle

namespace FluxHex
open FluxCycle
open scoped BigOperators
lemma grid_sum_neighbors (a b : ℤ) (f : Cell → FluxCycle.F₂) :
    (∑ w ∈ ({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell), f w)
    = f (a+1,b)+f (a-1,b)+f (a,b+1)+f (a,b-1)+f (a-1,b+1)+f (a+1,b-1) := by
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] <;> abel

theorem every_dual_cycle_contains_unique_diagonal (H : Finset Cell)
    (hB : IsBenzenoid H) (a₀ b₀ : ℤ) (s : Bool)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a₀,b₀,s))
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle) :
    (c.map (⟨Subtype.val, fun {_ _} h => h⟩ :
      cellGraph.induce (H : Set Cell) →g cellGraph)).toSubgraph.Adj
      (a₀+1,b₀) (a₀,b₀+1) := by
  classical
  by_contra hnc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have hcut : d a₀ b₀=0 := by
    by_contra hn
    exact hnc ((flag_nonzero p _ _).mp hn)
  have allzero := one_triangle_cut_no_even_flags H hB a₀ b₀ s huniq h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) hcut heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity

/-- The finite F₂ fill of every even edge flag vanishes on all elementary
triangles not actually contained in a hole-free physical cell set. -/
theorem finite_triangle_fill_support (H : Finset Cell) (hB : IsBenzenoid H)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    ∃ U D : ℤ → ℤ → FluxParity.F₂,
      (∀ a b, U a b + D a (b-1) = h a b) ∧
      (∀ a b, U a b + D (a-1) b = v a b) ∧
      (∀ a b, U a b + D a b = d a b) ∧
      (∀ a b, ¬ cellsOf (a,b,true) ⊆ H → U a b=0) ∧
      (∀ a b, ¬ cellsOf (a,b,false) ⊆ H → D a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have Uout (a b : ℤ) (hn : ¬ cellsOf (a,b,true) ⊆ H) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have Dout (a b : ℤ) (hn : ¬ cellsOf (a,b,false) ⊆ H) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨U,D,eH,eV,eD,Uout,Dout⟩

end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end





section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- A genuine walk from a set to its outside crosses an actual edge. -/
theorem crossing_edge {V : Type*} (G : SimpleGraph V) (A : Set V)
    {a b : V} (p : G.Walk a b) (ha : a∈A) (hb : b∉A) :
    ∃ x y,x∈A ∧ y∉A ∧ G.Adj x y ∧ s(x,y)∈p.edges := by
  induction p with
  | nil => exact False.elim (hb ha)
  | @cons a c b hac q ih =>
    by_cases hc : c∈A
    · obtain ⟨x,y,hx,hy,hxy,he⟩ := ih hc hb
      exact ⟨x,y,hx,hy,hxy,by simp [SimpleGraph.Walk.edges_cons,he]⟩
    · exact ⟨a,c,ha,hc,hac,by simp [SimpleGraph.Walk.edges_cons]⟩

/-- Even when a connected graph is cut at a bridge, every vertex can
still reach at least one of the endpoints in the graph with that edge
deleted. No cardinality assumption. -/
theorem two_sides_after_delete {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (x y z : V) :
    (G.deleteEdges {s(x,y)}).Reachable x z ∨ (G.deleteEdges {s(x,y)}).Reachable y z := by
  let G' := G.deleteEdges {s(x,y)}
  have along {a b : V} (p : G.Walk a b) :
      G'.Reachable x a ∨ G'.Reachable y a →
      G'.Reachable x b ∨ G'.Reachable y b := by
    induction p with
    | nil => exact id
    | @cons a c b hac q ih =>
      intro h
      apply ih
      by_cases he : s(a,c)=s(x,y)
      · rcases (Sym2.eq_iff.mp he) with h|h
        · exact Or.inr (h.2.symm ▸ SimpleGraph.Reachable.rfl)
        · exact Or.inl (h.2.symm ▸ SimpleGraph.Reachable.rfl)
      · have h' : G'.Adj a c := SimpleGraph.deleteEdges_adj.mpr ⟨hac,by simpa using he⟩
        exact h.imp (fun g=>g.trans h'.reachable) (fun g=>g.trans h'.reachable)
  obtain ⟨p⟩ := hG.preconnected x z
  exact along p (Or.inl SimpleGraph.Reachable.rfl)

/-- When every simple cycle edge lies in one of two disjoint complete
cores, a genuine bridge separates those cores. The proof uses a simple
path, not edge-count estimates or numerical geometry. -/
theorem bridge_separates_complete_cores {V : Type*} (G : SimpleGraph V) (hG : G.Connected)
    (A B : Set V) (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAc : ∀ x y,x∈A → y∈A → x≠y → G.Adj x y)
    (hBc : ∀ x y,x∈B → y∈B → x≠y → G.Adj x y)
    (hcycle : ∀ u : V,∀ p : G.Walk u u,p.IsCycle →
      ∀ x y,p.toSubgraph.Adj x y → (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B)) :
    ∃ x y,x∈A ∧ y∉A ∧ G.Adj x y ∧ G.IsBridge s(x,y) ∧
      (∀ a∈A,(G.deleteEdges {s(x,y)}).Reachable x a) ∧
      (∀ b∈B,(G.deleteEdges {s(x,y)}).Reachable y b) := by
  classical
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hb' : b∉A := fun h=>Set.disjoint_left.mp hAB h hb
  obtain ⟨p,hp⟩ := hG.exists_isPath a b
  obtain ⟨x,y,hx,hy,hxy,he⟩ := crossing_edge G A p ha hb'
  have hxB : x∉B := fun h=>Set.disjoint_left.mp hAB hx h
  have hbridge : G.IsBridge s(x,y) := by
    apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (G.mem_edgeSet.mpr hxy)).mpr
    intro u c hc he'
    have h := hcycle u c hc x y (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he')
    exact h.elim (fun h=>hy h.2) (fun h=>hxB h.1)
  let G' := G.deleteEdges {s(x,y)}
  have hAc' (u : V) (hu : u∈A) : G'.Reachable x u := by
    by_cases h : x=u
    · subst u; exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hAc x u hx hu h,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun he=>he.elim (fun h=>hy (h.2 ▸ hu)) (fun h=>hy (h.1 ▸ hx))
  have hBc' (u : V) (hu : u∈B) : G'.Reachable b u := by
    by_cases h : b=u
    · subst u; exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      apply SimpleGraph.deleteEdges_adj.mpr
      refine ⟨hBc b u hb hu h,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun he=>he.elim (fun h=>hxB (h.1 ▸ hb)) (fun h=>hxB (h.2 ▸ hu))
  have habridge : ¬ G'.Reachable x y := SimpleGraph.isBridge_iff.mp hbridge
  have hnay : ¬G'.Reachable a y := fun h=>habridge ((hAc' a ha).trans h)
  have hxb : ¬G'.Reachable x b := by
    intro hxb
    have hnby : ¬G'.Reachable b y := fun h=>habridge (hxb.trans h)
    exact (hp.isTrail.not_mem_edges_of_not_reachable (x:=x) hnay hnby) he
  have hyb : G'.Reachable y b := (two_sides_after_delete G hG x y b).resolve_left hxb
  exact ⟨x,y,hx,hy,hxy,hbridge,hAc',fun u hu=>hyb.trans (hBc' u hu)⟩

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- If every cycle contains one fixed edge and that edge is not a bridge,
    deleting it gives a tree. -/
theorem mandatory_edge_tree {V : Type*} (G : SimpleGraph V) (x y : V)
    (hconn : G.Connected) (hnb : ¬ G.IsBridge s(x,y))
    (hcy : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.toSubgraph.Adj x y) :
    (G.deleteEdges {s(x,y)}).IsTree := by
  refine ⟨hconn.connected_delete_edge_of_not_isBridge hnb, ?_⟩
  intro u p hp
  have hle : G.deleteEdges {s(x,y)} ≤ G := SimpleGraph.deleteEdges_le _
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h => h)).mpr hp
  have h := hcy u (p.mapLe hle) hp'
  have ha := (SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mp h
  have hd := p.toSubgraph.adj_sub ha
  exact (SimpleGraph.deleteEdges_adj.mp hd).2 (Set.mem_singleton _)

namespace FluxHex

/-- The diagonal endpoints of the unique complete triangular face are
    connected via its third cell even after their shared edge is deleted. -/
theorem unique_triangle_delete_diag_tree (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s) ⊆ H)
    (huniq : ∀ w : Vertex, cellsOf w ⊆ H → w=(a,b,s))
    (x y : ↑(H : Set Cell)) (hx : x.val=(a+1,b)) (hy : y.val=(a,b+1)) :
    ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).IsTree := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let c : Cell := if s then (a,b) else (a+1,b+1)
  have hc : c ∈ H := by apply htri; cases s <;> simp [c,cellsOf]
  let z : ↑(H : Set Cell) := ⟨c,hc⟩
  have hz : z.val=c := rfl
  have hxz : G.Adj x z := by
    change cellGraph.Adj x.val z.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzy : G.Adj z y := by
    change cellGraph.Adj z.val y.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hxy : x≠y := by
    intro e
    have := congrArg Subtype.val e
    rw [hx,hy] at this
    simp [Prod.mk.injEq] at this
  have hnb : ¬ G.IsBridge s(x,y) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    have h₁ : (G.deleteEdges {s(x,y)}).Adj x z := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hxz,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hzy.ne h.2) (fun h => hxy h.1)
    have h₂ : (G.deleteEdges {s(x,y)}).Adj z y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨hzy,?_⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      exact fun h => h.elim (fun h => hxz.ne h.1.symm) (fun h => hxy h.2.symm)
    exact h₁.reachable.trans h₂.reachable
  apply mandatory_edge_tree G x y hB.2.1 hnb
  intro u p hp
  have he := every_dual_cycle_contains_unique_diagonal H hB a b s huniq p hp
  rw [←hx,←hy,SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj] at he
  obtain ⟨u',v',hh,hu,hv⟩ := he
  have eu : u'=x := Subtype.ext hu
  have ev : v'=y := Subtype.ext hv
  rwa [eu,ev] at hh


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry
open scoped SimpleGraph BigOperators
open Finset

/-- A connected finite unicyclic graph with a distinguished triangle
    has a leaf outside that triangle unless the triangle is the entire graph. -/
theorem triangle_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V)
    (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hproper : ∃ w : V, w ∉ ({x,y,z} : Finset V)) :
    ∃ w : V, w ∉ ({x,y,z} : Finset V) ∧ G.degree w=1 := by
  classical
  letI : Nontrivial V := ⟨x,y,hxy.ne⟩
  have two {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) (hab : a≠b) :
      2 ≤ G.degree u := by
    have hsub : ({a,b} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · simpa using ha
      · simpa using hb
    have h := Finset.card_le_card hsub
    simpa [hab,G.card_neighborFinset_eq_degree] using h
  have three {u a b c : V} (ha : G.Adj u a) (hb : G.Adj u b) (hc : G.Adj u c)
      (hab : a≠b) (hac : a≠c) (hbc : b≠c) : 3 ≤ G.degree u := by
    have hsub : ({a,b,c} : Finset V) ⊆ G.neighborFinset u := by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · simpa using ha
      · simpa using hb
      · simpa using hc
    have h := Finset.card_le_card hsub
    simpa [hab,hac,hbc,G.card_neighborFinset_eq_degree] using h
  by_contra hn
  push_neg at hn
  have hle (u : V) : 2 ≤ G.degree u := by
    by_cases h : u∈({x,y,z}:Finset V)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at h
      rcases h with rfl|rfl|rfl
      · exact two hxy hzx.symm hyz.ne
      · exact two hyz hxy.symm hzx.ne
      · exact two hzx hyz.symm hxy.ne
    · have hp := hconn.preconnected.degree_pos_of_nontrivial u
      have hh := hn u h
      omega
  have htotal : (∑ u : V, (2:ℕ)) = ∑ u : V, G.degree u := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [Nat.mul_comm]
  have hdeg (u : V) : G.degree u=2 :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ) => hle v).mp htotal) u (Finset.mem_univ _)).symm
  have stable (u v : V) (h : G.Adj u v) (hu : u∈({x,y,z}:Finset V)) :
      v∈({x,y,z}:Finset V) := by
    by_contra hv
    have hvx : v≠x := fun e => hv (by simp [e])
    have hvy : v≠y := fun e => hv (by simp [e])
    have hvz : v≠z := fun e => hv (by simp [e])
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · have h := three hxy hzx.symm h hyz.ne hvy.symm hvz.symm
      rw [hdeg] at h; omega
    · have h := three hyz hxy.symm h hzx.ne hvz.symm hvx.symm
      rw [hdeg] at h; omega
    · have h := three hzx hyz.symm h hxy.ne hvx.symm hvy.symm
      rw [hdeg] at h; omega
  obtain ⟨w,hw⟩ := hproper
  let f : V → Prop := fun u => u∈({x,y,z}:Finset V)
  have he := FluxHex.connected_constant G hconn f
    (fun u v h => propext ⟨stable u v h,stable v u h.symm⟩) x w
  have hfw : f w := he ▸ (show f x by simp [f])
  exact hw hfw

namespace FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy

theorem triple_subset_iff (H : Finset Cell) (v : Vertex) :
    cellsOf v ⊆ H ↔ v∈verts H ∧ (cellsOf v∩H).card=3 := by
  constructor
  · intro hs
    have he : cellsOf v∩H=cellsOf v := Finset.inter_eq_left.mpr hs
    have hnon : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card]; decide)
    obtain ⟨c,hc⟩ := hnon
    exact ⟨(vert_iff H v).mpr ⟨c,hs hc,hc⟩,by rw [he,cells_card]⟩
  · rintro ⟨hv,hc⟩
    apply Finset.inter_eq_left.mp
    apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
    rw [hc,cells_card]

theorem unique_triple_subset (H : Finset Cell)
    (h : ((verts H).filter fun v => (cellsOf v∩H).card=3).card=1) :
    ∃ v : Vertex, cellsOf v⊆H ∧ ∀ w : Vertex, cellsOf w⊆H → w=v := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_eq_one.mp h
  have hvm : v∈(verts H).filter (fun w => (cellsOf w∩H).card=3) := by rw [hv];simp
  refine ⟨v,(triple_subset_iff _ _).mpr (Finset.mem_filter.mp hvm),?_⟩
  intro w hw
  have hm : w ∈ (verts H).filter (fun w => (cellsOf w∩H).card=3) := by
    rw [Finset.mem_filter]
    exact (triple_subset_iff H w).mp hw
  rw [hv,Finset.mem_singleton] at hm
  exact hm


end FluxHex
end Astra2.BenzenoidOneInterior.Geometry
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Every larger physical benzenoid with one complete triangle has a genuine
    dual leaf not in that triangle. -/
theorem one_interior_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (s : Bool)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s))
    (hproper : ∃ w∈H, w∉cellsOf (a,b,s)) :
    ∃ u : ↑(H : Set Cell), u.val∉cellsOf (a,b,s) ∧
      (cellGraph.induce (H : Set Cell)).degree u=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let x : ↑(H : Set Cell) := ⟨(a+1,b),htri (by cases s <;> simp [cellsOf])⟩
  let y : ↑(H : Set Cell) := ⟨(a,b+1),htri (by cases s <;> simp [cellsOf])⟩
  let c : Cell := if s then (a,b) else (a+1,b+1)
  let z : ↑(H : Set Cell) := ⟨c,htri (by cases s <;> simp [c,cellsOf])⟩
  have hx : x.val=(a+1,b) := rfl
  have hy : y.val=(a,b+1) := rfl
  have hz : z.val=c := rfl
  have hxy : G.Adj x y := by
    change cellGraph.Adj x.val y.val
    rw [hx,hy]
    apply (grid_neighbors ..).mpr
    right; right; right; right; right
    congr <;> omega
  have hyz : G.Adj y z := by
    change cellGraph.Adj y.val z.val
    rw [hy,hz]
    cases s <;> simp [c,grid_neighbors]
  have hzx : G.Adj z x := by
    change cellGraph.Adj z.val x.val
    rw [hx,hz]
    cases s <;> simp [c,grid_neighbors]
  have tree := unique_triangle_delete_diag_tree H hB a b s htri huniq x y hx hy
  have hmem : s(x,y) ∈ G.edgeFinset := by
    simpa using hxy
  have hcard := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  have hcd : (G.deleteEdges {s(x,y)}).edgeSet.ncard + 1 = Nat.card ↑(H : Set Cell) := by
    simpa only [Nat.card_coe_set_eq] using hcard
  rw [SimpleGraph.edgeSet_deleteEdges,
    Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr hxy)] at hcd
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell) := by
    rw [SimpleGraph.edgeFinset_card, Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    exact hcd
  have hcore (v : ↑(H : Set Cell)) :
      v∈({x,y,z}:Finset ↑(H : Set Cell)) ↔ v.val∈cellsOf (a,b,s) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,Subtype.ext_iff,hx,hy,hz]
    cases s <;> simp [c,cellsOf] <;> tauto
  obtain ⟨w,hw,hwo⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  have hnoncore : w'∉({x,y,z}:Finset ↑(H : Set Cell)) :=
    fun h => hwo ((hcore w').mp h)
  obtain ⟨u,hu,hd⟩ := triangle_outside_leaf G hB.2.1 hgcard x y z hxy hyz hzx
    ⟨w',hnoncore⟩
  exact ⟨u,fun h => hu ((hcore u).mpr h),hd⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Deleting a genuine leaf cell preserves both adjacently connected region
    and connected empty-cell complement. This is general, not a finite test. -/
theorem benzenoid_erase_dual_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (u : ↑(H : Set Cell)) (hdeg : (cellGraph.induce (H : Set Cell)).degree u=1) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  change G.degree u=1 at hdeg
  obtain ⟨w,hw,hunique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  let T := H.erase u.val
  have hwT : w.val∈T := by
    refine Finset.mem_erase.mpr ⟨?_,w.property⟩
    intro e
    exact hw.ne (Subtype.ext e.symm)
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : G.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hB.2.1.induce_compl_singleton_of_degree_eq_one hdeg).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
        let l' : ↑(H:Set Cell) := ⟨l,hL⟩
        have hR' : G.Adj u r' := hr
        have hL' : G.Adj u l' := hl
        have e : r=l := congrArg Subtype.val ((hunique r' hR').trans (hunique l' hL').symm)
        unfold r l at e
        have := (Prod.mk.inj e).1
        omega
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (T:Set Cell)ᶜ = (H:Set Cell)ᶜ ∪ {u.val} := by
    ext d
    change d∉H.erase u.val ↔ d∉H ∨ d=u.val
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u.val}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (T:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  exact ⟨⟨w.val,hwT⟩,hConnT,hC⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- An actual finite cell set obtained from a prescribed core by successive
    single-edge leaf grafts. -/
inductive GraftedCells (core : Finset Cell) : Finset Cell → Prop where
  | base : GraftedCells core core
  | add (S : Finset Cell) (c : Cell) :
      GraftedCells core S → c∉S →
      (∃! d : Cell, d∈S ∧ cellGraph.Adj c d) →
      GraftedCells core (insert c S)

/-- The arbitrary-size physical one-interior-vertex geometry is a genuine
    triangle core followed by successive single-edge grafts. -/
theorem one_interior_graft_order (H : Finset Cell) (a b : ℤ) (s : Bool)
    (hB : IsBenzenoid H)
    (htri : cellsOf (a,b,s)⊆H)
    (huniq : ∀ w : Vertex, cellsOf w⊆H → w=(a,b,s)) :
    GraftedCells (cellsOf (a,b,s)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    by_cases h : H=cellsOf (a,b,s)
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H, w∉cellsOf (a,b,s) := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn htri)
      obtain ⟨u,hu,hdeg⟩ := one_interior_physical_leaf H hB a b s htri huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have htriS : cellsOf (a,b,s)⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e => hu (e ▸ hw),htri hw⟩
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) : w=(a,b,s) :=
        huniq w (fun x hx => Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS htriS huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv,hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e => hv.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell, d∈S ∧ cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H:Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H:Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

/-- The actual registered predicate with exactly one triple vertex produces
    a concrete triangular core/graft history. -/
theorem one_interior_graft_of_card (H : Finset Cell) (hB : IsBenzenoid H)
    (h : ((verts H).filter fun w => (cellsOf w∩H).card=3).card=1) :
    ∃ a b : ℤ, ∃ s : Bool, GraftedCells (cellsOf (a,b,s)) H := by
  obtain ⟨⟨a,b,s⟩,htri,huniq⟩ := unique_triple_subset H h
  exact ⟨a,b,s,one_interior_graft_order H a b s hB htri huniq⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma core_subset_of_grafted {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Partition the actual physical cell set by the three roots of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft (core : Fin 3 → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartition core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  core_subset_of_grafted (p.graft i) (by simp)

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
open FluxParity FluxCycle
theorem no_even_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (h v d : ℤ → ℤ → FluxParity.F₂)
    (hh : ∀ a b, h a b≠0 → (a,b)∈H ∧ (a+1,b)∈H)
    (hv : ∀ a b, v a b≠0 → (a,b)∈H ∧ (a,b+1)∈H)
    (hd : ∀ a b, d a b≠0 → (a+1,b)∈H ∧ (a,b+1)∈H)
    (even : ∀ a b, h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0) :
    (∀ a b, h a b=0) ∧ (∀ a b, v a b=0) ∧ (∀ a b, d a b=0) := by
  obtain ⟨B,A,hlo,hhi⟩ := cell_bounds H
  have hloH (a b : ℤ) (hb:b<B) : h a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hh a b hn).1
  have hloV (a b : ℤ) (hb:b<B) : v a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hv a b hn).1
  have hloD (a b : ℤ) (hb:b<B) : d a b=0 := by
    by_contra hn
    exact hlo _ _ hb (hd a b hn).1
  obtain ⟨U,D,eH,eV,eD,far⟩ := triangle_fill B h v d hloH hloV hloD even
  have missing (a b : ℤ) (hc : (a,b)∉H) :
      U (a-1) b=U a b ∧ U a (b-1)=U a b ∧
      D (a-1) b=U a b ∧ D a (b-1)=U a b ∧ D (a-1) (b-1)=U a b := by
    have zH : h a b=0 := by by_contra hn; exact hc (hh a b hn).1
    have zV : v a b=0 := by by_contra hn; exact hc (hv a b hn).1
    have zHL : h (a-1) b=0 := by
      by_contra hn
      have e := (hh (a-1) b hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zVD : v a (b-1)=0 := by
      by_contra hn
      have e := (hv a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDL : d (a-1) b=0 := by
      by_contra hn
      have e := (hd (a-1) b hn).1
      exact hc (by simpa only [sub_add_cancel] using e)
    have zDD : d a (b-1)=0 := by
      by_contra hn
      have e := (hd a (b-1) hn).2
      exact hc (by simpa only [sub_add_cancel] using e)
    have e1 : D a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eH,zH])).symm
    have e2 : D (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eV,zV])).symm
    have e3 : U (a-1) b=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDL])).trans e2
    have e4 : U a (b-1)=U a b := (eq_of_sum_zero _ _ (by rw [eD,zDD])).trans e1
    have e5 : D (a-1) (b-1)=U a b :=
      (eq_of_sum_zero _ _ (by rw [eH,zHL])).symm.trans e3
    exact ⟨e3,e4,e2,e1,e5⟩
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell)) (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      U c.1.1 c.1.2=U e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change U a b=U i j
    rcases (grid_neighbors a b i j).mp ha with h|h|h|h|h|h
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing (a+1) b he).1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      simpa only [add_sub_cancel_right] using (missing a (b+1) he).2.1
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).2.1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a+1) (b-1) he).1)
    · have eq := Prod.mk.inj h
      rw [eq.1,eq.2] at he ⊢
      exact (missing a b hc).1.symm.trans (by
        simpa only [add_sub_cancel_right] using (missing (a-1) (b+1) he).2.1)
  have fcol : ∀ b, h (A+1) b=0 ∧ d (A+1) b=0 := by
    intro b
    constructor
    · by_contra hn
      exact hhi _ _ (by omega) (hh _ _ hn).1
    · by_contra hn
      exact hhi _ _ (by omega) (hd _ _ hn).2
  have fmiss : (A+1,0)∉H := hhi _ _ (by omega)
  have Uzero (a b : ℤ) (hc:(a,b)∉H) : U a b=0 := by
    have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => U c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(A+1,0),fmiss⟩
    exact e.trans (far (A+1) fcol 0).1
  have AU (a b : ℤ) : U a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,true))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · exact Uzero a b hc
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.1
  have AD (a b : ℤ) : D a b=0 := by
    obtain ⟨c,hm,hc⟩ := Finset.not_subset.mp (no_triple H hcata (a,b,false))
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have e := missing (a+1) b hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.1
    · have e := missing a (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.1
    · have e := missing (a+1) (b+1) hc
      simpa only [add_sub_cancel_right,Uzero _ _ hc] using e.2.2.2.2
  exact ⟨fun a b => by simpa only [AU,AD,add_zero] using (eH a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eV a b).symm,
    fun a b => by simpa only [AU,AD,add_zero] using (eD a b).symm⟩

theorem dual_acyclic (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2) :
    (cellGraph.induce (H : Set Cell)).IsAcyclic := by
  classical
  intro u c hc
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  have allzero := no_even_flags H hB hcata h v d
    (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
    (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hadj := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,b,ha⟩ : ∃ a b, φ u=(a,b) := ⟨(φ u).1,(φ u).2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, p.snd=(i,j) := ⟨p.snd.1,p.snd.2,rfl⟩
  have hadj' : p.toSubgraph.Adj (a,b) (i,j) := by simpa only [ha,hb] using hadj
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hadj'
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hadj') with e|e|e|e|e|e
  · rw [e] at H0
    exact H0 (allzero.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [h,sub_add_cancel] using allzero.1 (a-1) b)
  · rw [e] at H0
    exact H0 (allzero.2.1 a b)
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [v,sub_add_cancel] using allzero.2.1 a (b-1))
  · rw [e,flag_symm] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 a (b-1))
  · rw [e] at H0
    exact H0 (by simpa only [d,sub_add_cancel] using allzero.2.2 (a-1) b)

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
lemma cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v) (hd : d∈cellsOf v)
    (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega


lemma corners_card (c : Cell) : (corners c).card=6 := by
  rcases c with ⟨a,b⟩
  unfold corners
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.card_insert_of_notMem,Finset.card_singleton]
  <;> decide


lemma corner_inter_right (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b) = {(a,b,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_up (a b : ℤ) :
    corners (a,b) ∩ corners (a,b+1) = {(a,b,true),(a-1,b,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma corner_inter_diag (a b : ℤ) :
    corners (a,b) ∩ corners (a+1,b-1) = {(a,b-1,true),(a,b-1,false)} := by
  ext x
  rcases x with ⟨i,j,t⟩
  cases t <;> simp [corners,Prod.mk.injEq] <;> omega

lemma overlap_card (c d : Cell) (h : cellGraph.Adj c d) :
    (corners c ∩ corners d).card=2 := by
  rcases c with ⟨a,b⟩
  rcases d with ⟨i,j⟩
  have H := (grid_neighbors a b i j).mp h
  have right (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b)).card=2 := by
    rw [corner_inter_right,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have up (a b : ℤ) : (corners (a,b) ∩ corners (a,b+1)).card=2 := by
    rw [corner_inter_up,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  have diag (a b : ℤ) : (corners (a,b) ∩ corners (a+1,b-1)).card=2 := by
    rw [corner_inter_diag,Finset.card_insert_of_notMem,Finset.card_singleton]
    simp
  rcases H with h|h|h|h|h|h <;> rw [h]
  · exact right a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using right (a-1) b
  · exact up a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel] using up a (b-1)
  · exact diag a b
  · rw [Finset.inter_comm]
    simpa only [sub_add_cancel,add_sub_cancel_right] using diag (a-1) (b+1)


end FluxHex

end

section
namespace FluxHex
theorem verts_card_tree_core
    (cellsAdj : ∀ {v : Vertex} {c d : Cell}, c∈cellsOf v → d∈cellsOf v → c≠d → cellGraph.Adj c d)
    (cornersCard : ∀ c : Cell, (corners c).card=6)
    (overlapCard : ∀ c d : Cell, cellGraph.Adj c d → (corners c ∩ corners d).card=2)
    (S : Finset Cell) :
    (cellGraph.induce (S : Set Cell)).IsTree → (verts S).card=4*S.card+2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hT
    have hnon : S.Nonempty := by
      obtain ⟨u⟩ := hT.connected.nonempty
      exact ⟨u.val,u.property⟩
    by_cases h1 : S.card=1
    · obtain ⟨c,rfl⟩ := Finset.card_eq_one.mp h1
      simp [verts,cornersCard]
    have htwo : 1<S.card := by have := Finset.card_pos.mpr hnon; omega
    let G := cellGraph.induce (S:Set Cell)
    haveI : Nontrivial ↑(S:Set Cell) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using htwo)
    obtain ⟨u,hu⟩ := hT.exists_vert_degree_one_of_nontrivial
    change (G.neighborFinset u).card=1 at hu
    obtain ⟨w,hw⟩ := Finset.card_eq_one.mp hu
    have huw : G.Adj u w := by
      rw [←SimpleGraph.mem_neighborFinset,hw]
      simp
    let T := S.erase u.val
    have hwT : w.val∈T := by
      refine Finset.mem_erase.mpr ⟨?_,w.property⟩
      intro e
      exact huw.ne (Subtype.ext e.symm)
    have hTsub : (T : Set Cell)⊆(S:Set Cell) := by
      intro x hx
      exact Finset.mem_of_mem_erase hx
    let f : G.induce ({u}ᶜ : Set ↑(S:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
      ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
        ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>h⟩
    have hsurj : Function.Surjective f := by
      intro x
      let y : ↑(S:Set Cell) := ⟨x.val,hTsub x.property⟩
      have hy : y∈({u}ᶜ:Set ↑(S:Set Cell)) := by
        intro e
        exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
      refine ⟨⟨y,hy⟩,?_⟩
      exact Subtype.ext rfl
    have hu' : G.degree u=1 := by exact hu
    have connT : (cellGraph.induce (T:Set Cell)).Connected :=
      (hT.connected.induce_compl_singleton_of_degree_eq_one hu').map f hsurj
    have acT : (cellGraph.induce (T:Set Cell)).IsAcyclic :=
      hT.isAcyclic.embedding (cellGraph.induceHomOfLE hTsub)
    have hcard := ih T (Finset.erase_ssubset u.property) ⟨connT,acT⟩
    have eq1 : corners u.val ∩ verts T = corners u.val ∩ corners w.val := by
      ext v
      simp only [Finset.mem_inter,vert_iff]
      constructor
      · rintro ⟨hvu,⟨x,hx,hvx⟩⟩
        have hn : x≠u.val := (Finset.mem_erase.mp hx).1
        have adj := cellsAdj ((corner_iff _ _).mp hvu) hvx hn.symm
        let x' : ↑(S:Set Cell) := ⟨x,hTsub hx⟩
        have ha : G.Adj u x' := adj
        have hm : x'∈G.neighborFinset u := by
          rw [SimpleGraph.mem_neighborFinset]
          exact ha
        rw [hw,Finset.mem_singleton] at hm
        have he : x=w.val := congrArg Subtype.val hm
        exact ⟨hvu,(corner_iff _ _).mpr (he ▸ hvx)⟩
      · rintro ⟨hvu,hvw⟩
        exact ⟨hvu,⟨w.val,hwT,(corner_iff _ _).mp hvw⟩⟩
    have eUnion : verts S=corners u.val ∪ verts T := by
      unfold verts
      rw [← Finset.biUnion_insert,Finset.insert_erase u.property]
    have e := Finset.card_union_add_card_inter (corners u.val) (verts T)
    have ee : (corners u.val ∩ corners w.val).card=2 := overlapCard u.val w.val huw
    rw [←eUnion,eq1,cornersCard,ee,hcard] at e
    have ht : T.card+1=S.card := by
      rw [Finset.card_erase_of_mem u.property]
      omega
    omega



end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

lemma coreCells_image (a b : ℤ) (s : Bool) :
    Finset.univ.image (coreCells a b s)=cellsOf (a,b,s) := by
  classical
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> cases s <;> simp [coreCells,cellsOf]
  · intro hc
    cases s
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc
      rcases hc with rfl|rfl|rfl
      · exact ⟨2,rfl⟩
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩

lemma coreCells_adj (a b : ℤ) (s : Bool) (i j : Fin 3) (hne : i≠j) :
    cellGraph.Adj (coreCells a b s i) (coreCells a b s j) := by
  fin_cases i <;> fin_cases j <;> cases s <;> simp_all [coreCells,grid_neighbors,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev Cell := ℤ × ℤ
abbrev Vertex := ℤ × ℤ × Bool
def cellsOf : ℤ × ℤ × Bool → Finset (ℤ × ℤ)
  | (a, b, true) => {(a, b), (a + 1, b), (a, b + 1)}
  | (a, b, false) => {(a + 1, b), (a, b + 1), (a + 1, b + 1)}

def corners : ℤ × ℤ → Finset (ℤ × ℤ × Bool)
  | (a, b) => {(a, b, true), (a - 1, b, true), (a, b - 1, true),
      (a - 1, b - 1, false), (a - 1, b, false), (a, b - 1, false)}

def IsEdge (H : Finset (ℤ × ℤ)) (u v : ℤ × ℤ × Bool) : Prop :=
  u ≠ v ∧ (cellsOf u ∩ cellsOf v).card = 2 ∧ ∃ c ∈ cellsOf u ∩ cellsOf v, c ∈ H
def lace (u v : Vertex) : Prop := u≠v ∧ (cellsOf u ∩ cellsOf v).card=2

def coreCells (a b : ℤ) (s : Bool) : Fin 3 → Cell :=
  ![(a+1,b),(a,b+1),if s then (a,b) else (a+1,b+1)]

abbrev UpClassification : Prop :=
  ∀ (a b : ℤ) (w : Vertex),
    lace (a,b,true) w ↔ w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false)

abbrev DownClassification : Prop :=
  ∀ (a b : ℤ) (w : Vertex),
    lace (a,b,false) w ↔ w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true)

                                                                     
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

                                                                
                                                      
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

                                                                           
def terminalTranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (a+v.1,b+v.2.1,v.2.2)

lemma terminalTranslate_injective (a b : ℤ) : Function.Injective (terminalTranslate a b) := by
  rintro ⟨x,y,s⟩ ⟨u,v,t⟩ h
  simp only [terminalTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩

lemma terminal_translate (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k=terminalTranslate a b (terminal 0 0 s k) := by
  fin_cases k <;> cases s
  · change (a,b+1,true)=(a+(0:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b,false)=(a+(-1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b,true)=(a+(1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b-1,false)=(a+(0:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)

lemma terminalNext_translate (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminalNext a b s i k=terminalTranslate a b (terminalNext 0 0 s i k) := by
  fin_cases i <;> fin_cases k <;> cases s
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b-1,false)=(a+(1:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a+1,b-1,true)=(a+(1:ℤ),b+(-1:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b-1,false)=(a+(0:ℤ),b+(-1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a+1,b,true)=(a+(1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a-1,b+1,false)=(a+(-1:ℤ),b+(1:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b+1,true)=(a+(-1:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a-1,b,false)=(a+(-1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b+1,true)=(a+(0:ℤ),b+(1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a,b+1,false)=(a+(0:ℤ),b+(1:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b+1=b+(1:ℤ); omega) rfl)
  · change (a-1,b,true)=(a+(-1:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a-1=a+(-1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a+1,b,false)=(a+(1:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b-1,true)=(a+(0:ℤ),b+(-1:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b-1=b+(-1:ℤ); omega) rfl)
  · change (a,b,false)=(a+(0:ℤ),b+(0:ℤ),false)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)
  · change (a,b,true)=(a+(0:ℤ),b+(0:ℤ),true)
    exact Prod.ext (by change a=a+(0:ℤ); omega) (Prod.ext (by change b=b+(0:ℤ); omega) rfl)

                                                                
                                                                       
                                                                         
lemma origins_terminal_injective :
    ∀ (s : Bool) (i j : Fin 3),terminal 0 0 s i=terminal 0 0 s j→i=j := by
  decide +kernel

lemma origins_terminal_not_center :
    ∀ (s : Bool) (k : Fin 3),terminal 0 0 s k≠(0,0,s) := by
  decide +kernel

lemma origins_next_not_center :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k≠(0,0,s) := by
  decide +kernel

lemma origins_next_not_terminal :
    ∀ (s : Bool) (i k l : Fin 3),terminalNext 0 0 s i k≠terminal 0 0 s l := by
  decide +kernel

lemma origins_next_injective_offdiag :
    ∀ (s : Bool) (i k l : Fin 3),i≠k→i≠l→k≠l→
      terminalNext 0 0 s i k≠terminalNext 0 0 s i l := by
  decide +kernel

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  intro i j h
  rw [terminal_translate a b s i,terminal_translate a b s j] at h
  exact origins_terminal_injective s i j (terminalTranslate_injective a b h)

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  rw [terminal_translate]
  intro h
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  exact origins_terminal_not_center s k (terminalTranslate_injective a b (h.trans hc.symm))

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  rw [terminalNext_translate]
  intro h
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  exact origins_next_not_center s i k hik (terminalTranslate_injective a b (h.trans hc.symm))

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  rw [terminalNext_translate,terminal_translate]
  intro h
  exact origins_next_not_terminal s i k l (terminalTranslate_injective a b h)

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  rw [terminalNext_translate a b s i k,terminalNext_translate a b s i l]
  intro h
  exact origins_next_injective_offdiag s i k l hik hil hkl (terminalTranslate_injective a b h)

end Astra2.BenzenoidTerminalCoordinates

end

section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

def terminalCellTranslate (a b : ℤ) (c : Cell) : Cell :=
  (a+c.1,b+c.2)

def terminalTranslateEmbedding (a b : ℤ) : Vertex ↪ Vertex :=
  ⟨terminalTranslate a b,terminalTranslate_injective a b⟩

lemma terminalCoreCells_translate (a b : ℤ) (s : Bool) (i : Fin 3) :
    coreCells a b s i=terminalCellTranslate a b (coreCells 0 0 s i) := by
  fin_cases i <;> cases s
  · change (a+1,b)=(a+(1:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b=b+(0:ℤ); omega)
  · change (a+1,b)=(a+(1:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b=b+(0:ℤ); omega)
  · change (a,b+1)=(a+(0:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a,b+1)=(a+(0:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a+1,b+1)=(a+(1:ℤ),b+(1:ℤ))
    exact Prod.ext (by change a+1=a+(1:ℤ); omega) (by change b+1=b+(1:ℤ); omega)
  · change (a,b)=(a+(0:ℤ),b+(0:ℤ))
    exact Prod.ext (by change a=a+(0:ℤ); omega) (by change b=b+(0:ℤ); omega)

/-- All six corners translate by exactly the same injective physical
vertex map. Finite intersection of the original cell corners therefore
commutes with actual integer translation, not just their number. -/
lemma terminalCorners_translate (a b : ℤ) (c : Cell) :
    corners (terminalCellTranslate a b c)=(corners c).map (terminalTranslateEmbedding a b) := by
  rcases c with ⟨x,y⟩
  have hx : a+x-1=a+(x-1) := by omega
  have hy : b+y-1=b+(y-1) := by omega
  simp [terminalCellTranslate,corners,Finset.map_insert,Finset.map_singleton,
    terminalTranslateEmbedding,terminalTranslate,hx,hy]

lemma origins_core_corners_inter :
    ∀ (s : Bool) (i j k : Fin 3),i≠j→i≠k→j≠k→
      corners (coreCells 0 0 s i)∩corners (coreCells 0 0 s j)={(0,0,s),terminal 0 0 s k} := by
  decide +kernel

lemma origins_core_terminal_mem :
    ∀ (s : Bool) (i k : Fin 3),terminal 0 0 s k∈corners (coreCells 0 0 s i)↔i≠k := by
  decide +kernel

lemma origins_core_center_mem :
    ∀ (s : Bool) (i : Fin 3),(0,0,s)∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  let E := terminalTranslateEmbedding a b
  have hc : E (0,0,s)=(a,b,s) := by simp [E,terminalTranslateEmbedding,terminalTranslate]
  have ht : E (terminal 0 0 s k)=terminal a b s k := (terminal_translate a b s k).symm
  calc
    _ = (corners (coreCells 0 0 s i)∩corners (coreCells 0 0 s j)).map E := by
      rw [terminalCoreCells_translate a b s i,terminalCoreCells_translate a b s j,
        terminalCorners_translate a b (coreCells 0 0 s i),
        terminalCorners_translate a b (coreCells 0 0 s j),Finset.map_inter]
    _ = ({(0,0,s),terminal 0 0 s k} : Finset Vertex).map E := by
      rw [origins_core_corners_inter s i j k hij hik hjk]
    _ = _ := by rw [Finset.map_insert,Finset.map_singleton,hc,ht]

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  rw [terminal_translate a b s k,terminalCoreCells_translate a b s i,terminalCorners_translate a b (coreCells 0 0 s i)]
  change terminalTranslateEmbedding a b (terminal 0 0 s k)∈
      (corners (coreCells 0 0 s i)).map (terminalTranslateEmbedding a b) ↔ i≠k
  rw [Finset.mem_map']
  exact origins_core_terminal_mem s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  have hc : terminalTranslateEmbedding a b (0,0,s)=(a,b,s) := by
    simp [terminalTranslateEmbedding,terminalTranslate]
  rw [←hc,terminalCoreCells_translate a b s i,terminalCorners_translate a b (coreCells 0 0 s i),Finset.mem_map']
  exact origins_core_center_mem s i

end Astra2.BenzenoidTerminalCoordinates
end

section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  simp only [IsEdge,lace]
  constructor
  · rintro ⟨h1,h2,⟨d,hd,he⟩⟩
    rw [Finset.mem_singleton.mp he] at hd
    exact ⟨⟨h1,h2⟩,Finset.mem_inter.mp hd⟩
  · rintro ⟨⟨h1,h2⟩,h3,h4⟩
    exact ⟨h1,h2,⟨c,Finset.mem_inter.mpr ⟨h3,h4⟩,by simp⟩⟩

lemma terminalCellTranslate_injective (a b : ℤ) :
    Function.Injective (terminalCellTranslate a b) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simp only [terminalCellTranslate,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega⟩

def terminalCellTranslateEmbedding (a b : ℤ) : Cell ↪ Cell :=
  ⟨terminalCellTranslate a b,terminalCellTranslate_injective a b⟩

lemma terminalCellsOf_translate (a b : ℤ) (u : Vertex) :
    cellsOf (terminalTranslate a b u)=(cellsOf u).map (terminalCellTranslateEmbedding a b) := by
  rcases u with ⟨x,y,s⟩
  have hx : a+x+1=a+(x+1) := by omega
  have hy : b+y+1=b+(y+1) := by omega
  cases s <;>
    simp [terminalTranslate,cellsOf,Finset.map_insert,Finset.map_singleton,
      terminalCellTranslateEmbedding,terminalCellTranslate,hx,hy]

/-- The actual singleton physical edge relation, including the
intersection cardinality of the two incident-cell triangles, commutes
with integer translation. -/
lemma terminalEdge_translate (a b : ℤ) (c : Cell) (u v : Vertex) :
    IsEdge {terminalCellTranslate a b c} (terminalTranslate a b u) (terminalTranslate a b v) ↔
      IsEdge {c} u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (terminalTranslate_injective a b e)⟩
  have hmem (w : Vertex) : terminalCellTranslate a b c∈
      (cellsOf w).map (terminalCellTranslateEmbedding a b) ↔ c∈cellsOf w :=
    Finset.mem_map' (terminalCellTranslateEmbedding a b)
  simp only [edge_singleton_lace_iff,lace,terminalCellsOf_translate,
    ←Finset.map_inter,Finset.card_map,heq,hmem]

def terminalUntranslate (a b : ℤ) (v : Vertex) : Vertex :=
  (v.1-a,v.2.1-b,v.2.2)

lemma terminalTranslate_untranslate (a b : ℤ) (v : Vertex) :
    terminalTranslate a b (terminalUntranslate a b v)=v := by
  rcases v with ⟨x,y,t⟩
  simp [terminalTranslate,terminalUntranslate,Prod.mk.injEq] <;> omega

/-- The actual public corner-incidence equivalence, proved from
the same lattice definitions without importing the spectral graph. -/
lemma exact_corner_iff (c : Cell) (v : Vertex) : v∈corners c ↔ c∈cellsOf v := by
  rcases c with ⟨a,b⟩
  rcases v with ⟨x,y,s⟩
  cases s <;> simp [corners,cellsOf,Prod.mk.injEq] <;> omega

instance decidableSingletonEdge (H : Finset Cell) (u v : Vertex) :
    Decidable (IsEdge H u v) := by
  unfold IsEdge
  infer_instance

abbrev CoreOriginCorner (s : Bool) (i : Fin 3) :=
  {v : Vertex // v∈corners (coreCells 0 0 s i)}

/-- The exact literal six-corner kernel checks at the origin. A
non-corner cannot be a singleton cell edge, so these checks exhaust all
actual candidate neighbors without any arbitrary coordinate bound. -/
lemma origins_center_neighbors_check :
    ∀ (s : Bool) (i : Fin 3) (v : CoreOriginCorner s i),
      IsEdge {coreCells 0 0 s i} (0,0,s) v.val ↔
        ∃ k : Fin 3,i≠k ∧ v.val=terminal 0 0 s k := by
  decide +kernel

lemma origins_terminal_neighbors_check :
    ∀ (s : Bool) (i k : Fin 3),i≠k→∀ v : CoreOriginCorner s i,
      IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v.val ↔
        v.val=(0,0,s) ∨ v.val=terminalNext 0 0 s i k := by
  decide +kernel

lemma origins_next_mem :
    ∀ (s : Bool) (i k : Fin 3),i≠k→terminalNext 0 0 s i k∈corners (coreCells 0 0 s i) := by
  decide +kernel

lemma origins_core_center_neighbors (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (0,0,s) v ↔
      ∃ k : Fin 3,i≠k ∧ v=terminal 0 0 s k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_center_neighbors_check s i ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro ⟨k,hk,hv'⟩
      subst v
      exact False.elim (hv ((origins_core_terminal_mem s i k).mpr hk))

lemma origins_core_terminal_neighbors (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) v ↔
      v=(0,0,s) ∨ v=terminalNext 0 0 s i k := by
  by_cases hv : v∈corners (coreCells 0 0 s i)
  · exact origins_terminal_neighbors_check s i k hik ⟨v,hv⟩
  · constructor
    · intro h
      exact False.elim (hv ((exact_corner_iff _ _).mpr ((edge_singleton_lace_iff _ _ _).mp h).2.2))
    · rintro (rfl|rfl)
      · exact False.elim (hv (origins_core_center_mem s i))
      · exact False.elim (hv (origins_next_mem s i k hik))

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3,i≠k ∧ v=terminal a b s k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (0,0,s) w := by
      rw [terminalCoreCells_translate a b s i,←hc,←hv,terminalEdge_translate]
    _ ↔ ∃ k : Fin 3,i≠k ∧ w=terminal 0 0 s k :=
      origins_core_center_neighbors s i w
    _ ↔ _ := by
      constructor
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,?_⟩
        rw [terminal_translate a b s k,←hw,hv]
      · rintro ⟨k,hk,hw⟩
        refine ⟨k,hk,terminalTranslate_injective a b ?_⟩
        rw [hv,hw,terminal_translate a b s k]

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  let w := terminalUntranslate a b v
  have hv : terminalTranslate a b w=v := terminalTranslate_untranslate a b v
  have hc : terminalTranslate a b (0,0,s)=(a,b,s) := by simp [terminalTranslate]
  calc
    _ ↔ IsEdge {coreCells 0 0 s i} (terminal 0 0 s k) w := by
      rw [terminalCoreCells_translate a b s i,terminal_translate a b s k,←hv,terminalEdge_translate]
    _ ↔ w=(0,0,s) ∨ w=terminalNext 0 0 s i k :=
      origins_core_terminal_neighbors s i k hik w
    _ ↔ _ := by
      constructor
      · rintro (hw|hw)
        · exact Or.inl (hv.symm.trans ((congrArg (terminalTranslate a b) hw).trans hc))
        · right
          rw [terminalNext_translate a b s i k,←hw,hv]
      · rintro (hw|hw)
        · left
          apply terminalTranslate_injective a b
          rw [hv,hw,hc]
        · right
          apply terminalTranslate_injective a b
          rw [hv,hw,terminalNext_translate a b s i k]

end Astra2.BenzenoidTerminalCoordinates
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

                                                                     
def terminal (a b : ℤ) (s : Bool) : Fin 3 → Vertex :=
  ![if s then (a-1,b,false) else (a,b+1,true),
    if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)]

                                                                
                                                      
def terminalNext (a b : ℤ) (s : Bool) (i k : Fin 3) : Vertex :=
  if s then
    (![![(a,b,true),(a+1,b-1,true),(a+1,b,true)],
       ![(a-1,b+1,true),(a,b,true),(a,b+1,true)],
       ![(a-1,b,true),(a,b-1,true),(a,b,true)]] : Fin 3 → Fin 3 → Vertex) i k
  else
    (![![(a,b,false),(a+1,b-1,false),(a,b-1,false)],
       ![(a-1,b+1,false),(a,b,false),(a-1,b,false)],
       ![(a,b+1,false),(a+1,b,false),(a,b,false)]] : Fin 3 → Fin 3 → Vertex) i k

lemma terminal_injective (a b : ℤ) (s : Bool) : Function.Injective (terminal a b s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_injective a b s

lemma terminal_ne_center (a b : ℤ) (s : Bool) (k : Fin 3) :
    terminal a b s k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminal_ne_center a b s k

lemma core_corners_inter (a b : ℤ) (s : Bool) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    corners (coreCells a b s i)∩corners (coreCells a b s j)={(a,b,s),terminal a b s k} := by
  exact Astra2.BenzenoidTerminalCoordinates.core_corners_inter a b s i j k hij hik hjk

lemma core_terminal_mem_iff (a b : ℤ) (s : Bool) (i k : Fin 3) :
    terminal a b s k∈corners (coreCells a b s i) ↔ i≠k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_mem_iff a b s i k

lemma core_center_mem (a b : ℤ) (s : Bool) (i : Fin 3) :
    (a,b,s)∈corners (coreCells a b s i) := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_mem a b s i

lemma edge_singleton_lace_iff (c : Cell) (u v : Vertex) :
    IsEdge {c} u v ↔ lace u v ∧ c∈cellsOf u ∧ c∈cellsOf v := by
  exact Astra2.BenzenoidTerminalCoordinates.edge_singleton_lace_iff c u v

lemma core_center_neighbors (a b : ℤ) (s : Bool) (i : Fin 3) (v : Vertex) :
    IsEdge {coreCells a b s i} (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_center_neighbors a b s i v

lemma core_terminal_neighbors (a b : ℤ) (s : Bool) (i k : Fin 3)
    (hik : i≠k) (v : Vertex) :
    IsEdge {coreCells a b s i} (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  exact Astra2.BenzenoidTerminalCoordinates.core_terminal_neighbors a b s i k hik v

lemma terminalNext_ne_center (a b : ℤ) (s : Bool) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k ≠ (a,b,s) := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_center a b s i k hik

lemma terminalNext_ne_terminal (a b : ℤ) (s : Bool) (i k l : Fin 3) :
    terminalNext a b s i k ≠ terminal a b s l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_ne_terminal a b s i k l

lemma terminalNext_inj_offdiag (a b : ℤ) (s : Bool) (i k l : Fin 3)
    (hik : i≠k) (hil : i≠l) (hkl : k≠l) :
    terminalNext a b s i k ≠ terminalNext a b s i l := by
  exact Astra2.BenzenoidTerminalCoordinates.terminalNext_inj_offdiag a b s i k l hik hil hkl


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma grafted_core_subset {core S : Finset Cell} (h : GraftedCells core S) :
    core⊆S := by
  induction h with
  | base => exact Finset.Subset.rfl
  | add S c h hc hneighbor ih => exact ih.trans (Finset.subset_insert c S)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_branch (r : Cell) (A E : Finset Cell)
    (hg : GraftedCells {r} A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c≠r → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (insert r E) := by
  classical
  induction hg with
  | base => simpa [Finset.singleton_union] using hB
  | add S c hg hc hneighbor ih =>
    have hroot : r∈S := grafted_core_subset hg (by simp)
    have hcr : c≠r := by
      intro e
      exact hc (by simpa [e] using hroot)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c≠r → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma erase_if_conn_and_outside (H : Finset Cell) (hB : IsBenzenoid H)
    (u : Cell) (hConn : (cellGraph.induce (H.erase u : Set Cell)).Connected)
    (houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u c) :
    IsBenzenoid (H.erase u) := by
  classical
  obtain ⟨c,hc,huc⟩ := houtside
  have he : (H.erase u : Set Cell)ᶜ = (H : Set Cell)ᶜ ∪ {u} := by
    ext d
    change d∉H.erase u ↔ d∉H ∨ d=u
    simp only [Finset.mem_erase]
    tauto
  have hsingle : (cellGraph.induce ({u}:Set Cell)).Preconnected :=
    SimpleGraph.Preconnected.of_subsingleton
  have hC : (cellGraph.induce (H.erase u:Set Cell)ᶜ).Connected := by
    rw [he]
    exact SimpleGraph.connected_induce_union hB.2.2.preconnected hsingle hc
      (Set.mem_singleton _) huc.symm
  obtain ⟨v⟩ := hConn.nonempty
  exact ⟨⟨v.val,v.property⟩,hConn,hC⟩

/-- A triangle tip with exactly the two other triangle vertices as its cell
    neighbors can be removed, retaining the registered physical benzenoid. -/
theorem benzenoid_erase_triangle_tip (H : Finset Cell) (hB : IsBenzenoid H)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj]
    (u v w : ↑(H : Set Cell))
    (huv : (cellGraph.induce (H : Set Cell)).Adj u v)
    (hvw : (cellGraph.induce (H : Set Cell)).Adj v w)
    (hwu : (cellGraph.induce (H : Set Cell)).Adj w u)
    (honly : ∀ j, (cellGraph.induce (H : Set Cell)).Adj u j → j=v ∨ j=w) :
    IsBenzenoid (H.erase u.val) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let K := G.deleteEdges {s(u,v)}
  have hle : K≤G := SimpleGraph.deleteEdges_le _
  have huwK : K.Adj u w := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hwu.symm,?_⟩
    simp [Sym2.eq_iff,huv.ne,hvw.ne.symm]
  have hwvK : K.Adj w v := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hvw.symm,?_⟩
    simp [Sym2.eq_iff,hwu.ne,hvw.ne.symm]
  have hnbr : ¬ G.IsBridge s(u,v) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact huwK.reachable.trans hwvK.reachable
  have hK : K.Connected := hB.2.1.connected_delete_edge_of_not_isBridge hnbr
  have hdK : K.degree u=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨w,huwK,?_⟩
    intro j hj
    rcases honly j (hle hj) with e|e
    · exfalso
      subst j
      exact (SimpleGraph.deleteEdges_adj.mp hj).2 (Set.mem_singleton _)
    · exact e
  let T := H.erase u.val
  have hTsub : (T : Set Cell)⊆(H:Set Cell) := by
    intro x hx
    exact Finset.mem_of_mem_erase hx
  let f : K.induce ({u}ᶜ : Set ↑(H:Set Cell)) →g cellGraph.induce (T:Set Cell) :=
    ⟨fun x => ⟨x.val.val, Finset.mem_erase.mpr
      ⟨fun e => x.property (Subtype.ext e),x.val.property⟩⟩, fun {_ _} h=>hle h⟩
  have hsurj : Function.Surjective f := by
    intro x
    let y : ↑(H:Set Cell) := ⟨x.val,hTsub x.property⟩
    have hy : y∈({u}ᶜ:Set ↑(H:Set Cell)) := by
      intro e
      exact (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val e)
    refine ⟨⟨y,hy⟩,?_⟩
    exact Subtype.ext rfl
  have hConnT : (cellGraph.induce (T:Set Cell)).Connected :=
    (hK.induce_compl_singleton_of_degree_eq_one hdK).map f hsurj
  let r : Cell := (u.val.1+1,u.val.2)
  let l : Cell := (u.val.1-1,u.val.2)
  let p : Cell := (u.val.1,u.val.2+1)
  have hr : cellGraph.Adj u.val r := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1+1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inl rfl)
  have hl : cellGraph.Adj u.val l := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1-1,u.val.2)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inl rfl))
  have hp : cellGraph.Adj u.val p := by
    change cellGraph.Adj (u.val.1,u.val.2) (u.val.1,u.val.2+1)
    exact (grid_neighbors ..).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hrl : r≠l := by simp [r,l,Prod.mk.injEq]; omega
  have hrp : r≠p := by simp [r,p,Prod.mk.injEq]
  have hlp : l≠p := by simp [l,p,Prod.mk.injEq]
  have houtside : ∃ c : Cell, c∉H ∧ cellGraph.Adj u.val c := by
    by_cases hR : r∈H
    · by_cases hL : l∈H
      · by_cases hP : p∈H
        · let r' : ↑(H:Set Cell) := ⟨r,hR⟩
          let l' : ↑(H:Set Cell) := ⟨l,hL⟩
          let p' : ↑(H:Set Cell) := ⟨p,hP⟩
          have hrl' : r'≠l' := fun e => hrl (congrArg Subtype.val e)
          have hrp' : r'≠p' := fun e => hrp (congrArg Subtype.val e)
          have hlp' : l'≠p' := fun e => hlp (congrArg Subtype.val e)
          have eR := honly r' hr
          have eL := honly l' hl
          have eP := honly p' hp
          grind
        · exact ⟨p,hP,hp⟩
      · exact ⟨l,hL,hl⟩
    · exact ⟨r,hR,hr⟩
  exact erase_if_conn_and_outside H hB u.val hConnT houtside


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxCycle FluxParity
open scoped BigOperators

-- Symmetry of the authentic edge relation, as in @SirMacke's public alternate R1.
lemma isEdge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm, by rwa [Finset.inter_comm], by rwa [Finset.inter_comm]⟩

def primalGraph (H : Finset Cell) : SimpleGraph Vertex := SimpleGraph.fromRel (IsEdge H)

lemma primal_adj (H : Finset Cell) (u v : Vertex) :
    (primalGraph H).Adj u v ↔ IsEdge H u v := by
  constructor
  · intro h
    rcases h.2 with e|e
    · exact e
    · exact isEdge_symm e
  · intro h
    exact ⟨h.1,Or.inl h⟩

lemma primal_lace (H : Finset Cell) {u v : Vertex} (h : (primalGraph H).Adj u v) :
    lace u v := ⟨((primal_adj H u v).mp h).1,((primal_adj H u v).mp h).2.1⟩

noncomputable def ph {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b-1,false)
noncomputable def pv {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a-1,b,false)
noncomputable def pd {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ) :
    FluxParity.F₂ := flag p (a,b,true) (a,b,false)

lemma ph_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : ph p a b≠0) : (a,b)∈H ∨ (a+1,b)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_horizontal] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pv_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pv p a b≠0) : (a,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_vertical] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]
lemma pd_mem {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u) (a b : ℤ)
    (h : pd p a b≠0) : (a+1,b)∈H ∨ (a,b+1)∈H := by
  have e := (primal_adj H _ _).mp (p.toSubgraph.adj_sub ((flag_nonzero p _ _).mp h))
  obtain ⟨c,hc,hH⟩ := e.2.2
  rw [inter_diag] at hc
  simp at hc
  rcases hc with rfl|rfl <;> simp [hH]

lemma up_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a b+pv p a b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b-1,false),(a-1,b,false),(a,b,false)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,true) y) : y∈N := by
    rcases (lace_up a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,true) N hN
  change (∑ y ∈ ({(a,b-1,false),(a-1,b,false),(a,b,false)} : Finset Vertex), flag p (a,b,true) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simpa only [add_assoc] using e

lemma down_flag_even {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle) (a b : ℤ) :
    ph p a (b+1)+pv p (a+1) b+pd p a b=0 := by
  let N : Finset Vertex := {(a,b+1,true),(a+1,b,true),(a,b,true)}
  have hN (y : Vertex) (hy : (primalGraph H).Adj (a,b,false) y) : y∈N := by
    rcases (lace_down a b y).mp (primal_lace H hy) with rfl|rfl|rfl <;> simp [N]
  have e := cycle_neighbor_parity p hp (a,b,false) N hN
  change (∑ y ∈ ({(a,b+1,true),(a+1,b,true),(a,b,true)} : Finset Vertex), flag p (a,b,false) y)=0 at e
  simp (disch := (simp [Prod.mk.injEq] <;> omega)) only [Finset.sum_insert,Finset.sum_singleton] at e
  unfold ph pv pd
  simp only [add_sub_cancel_right]
  rw [flag_symm p (a,b+1,true) (a,b,false),flag_symm p (a+1,b,true) (a,b,false),
    flag_symm p (a,b,true) (a,b,false)]
  simpa only [add_assoc] using e

theorem primal_potential {H : Finset Cell} (hB : IsBenzenoid H)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    ∃ P : ℤ→ℤ→ FluxParity.F₂,
      (∀ a b, (a,b)∉H → P a b=0) ∧
      (∀ a b, P (a+1) b+P a b=ph p a b) ∧
      (∀ a b, P a (b+1)+P a b=pv p a b) ∧
      (∀ a b, P (a+1) b+P a (b+1)=pd p a b) := by
  obtain ⟨L,hL⟩ := (H.image Prod.fst).bddBelow
  have lo (a b:ℤ) (ha:a<L) : (a,b)∉H := by
    intro hm
    exact (not_le_of_gt ha) (hL (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.fst hm)))
  have hz : ∀ a<L-1, ∀ b, ph p a b=0 := by
    intro a ha b
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo (a+1) b (by omega) h
  have vz : ∀ a≤L-1, ∀ b, pv p a b=0 := by
    intro a ha b
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact lo a b (by omega) h
    · exact lo a (b+1) (by omega) h
  obtain ⟨P,far,eH,eV,eD⟩ := triangle_potential (L-1) (ph p) (pv p) (pd p) hz vz
    (up_flag_even p hp) (down_flag_even p hp)
  have hcH (a b : ℤ) (h1:(a,b)∉H) (h2:(a+1,b)∉H) : P (a+1) b=P a b := by
    apply eq_of_sum_zero
    rw [eH]
    by_contra hn
    rcases ph_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcV (a b : ℤ) (h1:(a,b)∉H) (h2:(a,b+1)∉H) : P a (b+1)=P a b := by
    apply eq_of_sum_zero
    rw [eV]
    by_contra hn
    rcases pv_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have hcD (a b : ℤ) (h1:(a+1,b)∉H) (h2:(a,b+1)∉H) : P (a+1) b=P a (b+1) := by
    apply eq_of_sum_zero
    rw [eD]
    by_contra hn
    rcases pd_mem p a b hn with h|h
    · exact h1 h
    · exact h2 h
  have adj_equal (c e : ↑((H : Set Cell)ᶜ : Set Cell))
      (ha : (cellGraph.induce (H : Set Cell)ᶜ).Adj c e) :
      P c.1.1 c.1.2=P e.1.1 e.1.2 := by
    obtain ⟨⟨a,b⟩,hc⟩ := c
    obtain ⟨⟨i,j⟩,he⟩ := e
    change (a,b)∉H at hc
    change (i,j)∉H at he
    change cellGraph.Adj (a,b) (i,j) at ha
    change P a b=P i j
    rcases (grid_neighbors a b i j).mp ha with e|e|e|e|e|e
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcH a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcH (a-1) b he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      exact (hcV a b hc he).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcV a (b-1) he (by simpa only [sub_add_cancel] using hc)
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using (hcD a (b-1) he (by simpa only [sub_add_cancel] using hc)).symm
    · have eq := Prod.mk.inj e
      rw [eq.1,eq.2] at he ⊢
      simpa only [sub_add_cancel] using hcD (a-1) b (by simpa only [sub_add_cancel] using hc) he
  refine ⟨P,?_,eH,eV,eD⟩
  intro a b hc
  have e := connected_constant (cellGraph.induce (H : Set Cell)ᶜ) hB.2.2
      (fun c => P c.1.1 c.1.2) adj_equal ⟨(a,b),hc⟩ ⟨(L-1,0),lo _ _ (by omega)⟩
  exact e.trans (far (L-1) le_rfl 0)

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxHex
open FluxParity FluxCycle
noncomputable def selected (H:Finset Cell) (P : ℤ→ℤ→FluxParity.F₂) : Finset Cell := by
  classical
  exact H.filter (fun c=>P c.1 c.2≠0)

lemma selected_iff (H : Finset Cell) (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0) (c:Cell) :
    c∈selected H P ↔ P c.1 c.2≠0 := by
  classical
  unfold selected
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hm : c∈H := by
      by_contra hn
      exact h (Pzero c.1 c.2 (by simpa using hn))
    exact Finset.mem_filter.mpr ⟨hm,h⟩

lemma flag0_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (w x : Vertex) (hn : w∉p.support) : flag p w x=0 := by
  by_contra h
  exact hn (p.mem_support_of_adj_toSubgraph ((flag_nonzero p w x).mp h))

lemma uniform_outside {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (P : ℤ→ℤ→FluxParity.F₂)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (w : Vertex) (hn : w∉p.support) (c d : Cell)
    (hc : c∈cellsOf w) (hd : d∈cellsOf w) : P c.1 c.2=P d.1 d.2 := by
  rcases w with ⟨a,b,t⟩
  cases t
  · have h1 : P (a+1) (b+1)=P a (b+1) := by
      apply eq_of_sum_zero
      rw [eH,ph,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    have h2 : P (a+1) (b+1)=P (a+1) b := by
      apply eq_of_sum_zero
      rw [eV,pv,add_sub_cancel_right,flag_symm]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [←h1,←h2]
  · have h1 : P (a+1) b=P a b := by
      apply eq_of_sum_zero
      rw [eH,ph]
      exact flag0_outside p _ _ hn
    have h2 : P a (b+1)=P a b := by
      apply eq_of_sum_zero
      rw [eV,pv]
      exact flag0_outside p _ _ hn
    simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> simp [h1,h2]


lemma up_common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (a b : ℤ) (y : Vertex) (hadj : p.toSubgraph.Adj (a,b,true) y) :
    ∃ c ∈ cellsOf (a,b,true) ∩ cellsOf y, c∈selected H P := by
  have nz := (flag_nonzero p _ _).mpr hadj
  rcases (laceU a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
  · have hn : P (a+1) b+P a (b+1)≠0 := by rw [eD,pd]; exact nz
    rw [inter_diag]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P (a+1) b+P a b≠0 := by rw [eH,ph]; exact nz
    rw [inter_horizontal]
    by_cases h : P (a+1) b=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a+1,b),by simp,(selected_iff H P Pzero _).mpr h⟩
  · have hn : P a (b+1)+P a b≠0 := by rw [eV,pv]; exact nz
    rw [inter_vertical]
    by_cases h : P a (b+1)=0
    · exact ⟨(a,b),by simp,(selected_iff H P Pzero _).mpr (by simpa [h] using hn)⟩
    · exact ⟨(a,b+1),by simp,(selected_iff H P Pzero _).mpr h⟩

lemma common_selected {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (laceU : ∀ a b (w : Vertex), lace (a,b,true) w ↔
      w=(a,b,false) ∨ w=(a,b-1,false) ∨ w=(a-1,b,false))
    (laceD : ∀ a b (w : Vertex), lace (a,b,false) w ↔
      w=(a,b,true) ∨ w=(a,b+1,true) ∨ w=(a+1,b,true))
    (P : ℤ→ℤ→FluxParity.F₂)
    (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (eH : ∀ a b, P (a+1) b+P a b=ph p a b)
    (eV : ∀ a b, P a (b+1)+P a b=pv p a b)
    (eD : ∀ a b, P (a+1) b+P a (b+1)=pd p a b)
    (x y : Vertex) (hadj : p.toSubgraph.Adj x y) :
    ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P := by
  rcases x with ⟨a,b,t⟩
  cases t
  · rcases (laceD a b y).mp (primal_lace H (p.toSubgraph.adj_sub hadj)) with rfl|rfl|rfl
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a b _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD a (b+1) _ hadj.symm
    · simpa only [Finset.inter_comm] using up_common_selected p laceU P Pzero eH eV eD (a+1) b _ hadj.symm
  · exact up_common_selected p laceU P Pzero eH eV eD a b y hadj

theorem selected_support_core {H : Finset Cell} {u : Vertex} (p : (primalGraph H).Walk u u)
    (hp : p.IsCycle)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (P : ℤ→ℤ→ZMod 2) (Pzero : ∀ a b, (a,b)∉H → P a b=0)
    (uniform : ∀ (w:Vertex), w∉p.support → ∀ c d : Cell,
      c∈cellsOf w → d∈cellsOf w → P c.1 c.2=P d.1 d.2)
    (common : ∀ x y : Vertex, p.toSubgraph.Adj x y →
      ∃ c ∈ cellsOf x ∩ cellsOf y, c∈selected H P)
    (w : Vertex) : w∈verts (selected H P) ↔ w∈p.support := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c,hc,hcv⟩ := (vert_iff _ w).mp h
    have hnz := (selected_iff H P Pzero c).mp hc
    apply no_triple H hcata w
    intro d hd
    by_contra hd0
    exact hnz ((uniform w hn c d hcv hd).trans
      (Pzero d.1 d.2 (by simpa using hd0)))
  · intro h
    have hn := hp.ncard_neighborSet_toSubgraph_eq_two h
    have he : 0<(p.toSubgraph.neighborSet w).ncard := by rw [hn]; decide
    obtain ⟨y,hy⟩ := (Set.ncard_pos (p.finite_neighborSet_toSubgraph (w:=w))).mp he
    obtain ⟨c,hc,hs⟩ := common w y hy
    exact (vert_iff _ w).mpr ⟨c,hs,(Finset.mem_inter.mp hc).1⟩

end FluxHex

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
section
namespace FluxConnected
theorem connected_colors {V C : Type*} (G : SimpleGraph C) {J : SimpleGraph V} {u : V}
    (p : J.Walk u u) (S : Set C) (incident : V→C→Prop)
    (hsup : ∀ w∈p.support, ∃ c∈S, incident w c)
    (hcover : ∀ c∈S, ∃ w∈p.support, incident w c)
    (hpair : ∀ w c d, incident w c → incident w d → c≠d → G.Adj c d)
    (hcommon : ∀ x y, p.toSubgraph.Adj x y → ∃ c∈S, incident x c ∧ incident y c) :
    (G.induce S).Connected := by
  classical
  let K := G.induce S
  have existsPick (w : p.toSubgraph.verts) : ∃ c∈S,incident w.val c :=
    hsup w.val (p.mem_verts_toSubgraph.mp w.property)
  let pick (w : p.toSubgraph.verts) : S :=
    ⟨Classical.choose (existsPick w),(Classical.choose_spec (existsPick w)).1⟩
  have pick_mem (w : p.toSubgraph.verts) : incident w.val (pick w).val :=
    (Classical.choose_spec (existsPick w)).2
  have reach_at (w : p.toSubgraph.verts) (c : S)
      (hc:incident w.val c.val) : K.Reachable (pick w) c := by
    by_cases h : pick w=c
    · rw [h]
    · apply SimpleGraph.Adj.reachable
      exact hpair w.val (pick w).val c.val (pick_mem w) hc (fun e=>h (Subtype.ext e))
  have picked_edge (x y : p.toSubgraph.verts) (e : p.toSubgraph.coe.Adj x y) :
      K.Reachable (pick x) (pick y) := by
    obtain ⟨c,hs,hcx,hcy⟩ := hcommon x.val y.val e
    let c' : S := ⟨c,hs⟩
    exact (reach_at x c' hcx).trans (reach_at y c' hcy).symm
  have reach_pick (x y : p.toSubgraph.verts) : K.Reachable (pick x) (pick y) := by
    obtain ⟨q⟩ := p.toSubgraph_connected x y
    induction q with
    | nil => rfl
    | cons h q ih => exact (picked_edge _ _ h).trans ih
  rw [SimpleGraph.connected_iff]
  constructor
  · intro c d
    obtain ⟨x,hx,hxc⟩ := hcover c.val c.property
    obtain ⟨y,hy,hyd⟩ := hcover d.val d.property
    let x' : p.toSubgraph.verts := ⟨x,p.mem_verts_toSubgraph.mpr hx⟩
    let y' : p.toSubgraph.verts := ⟨y,p.mem_verts_toSubgraph.mpr hy⟩
    exact (reach_at x' c hxc).symm.trans ((reach_pick x' y').trans (reach_at y' d hyd))
  · exact ⟨pick ⟨u,p.start_mem_verts_toSubgraph⟩⟩
end FluxConnected

end

section

open Equiv Equiv.Perm SimpleGraph
open scoped SimpleGraph
namespace FluxPermCycle

theorem cycleType_mod_of_graph {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α)
    (hcyc : ∀ (u : α) (p : G.Walk u u), p.IsCycle → p.length % 4=2)
    (σ : Perm α) (hσ : ∀ i, σ i≠i→G.Adj (σ i) i) :
    ∀ n∈σ.cycleType, n%4=2 := by
  classical
  intro n hn
  have hn2 := Equiv.Perm.two_le_of_mem_cycleType hn
  by_cases h2 : n=2
  · simp [h2]
  have h3 : 2<n := by omega
  obtain ⟨c,τ,heq,hd,hc,hcard⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
  obtain ⟨x,hx⟩ := hc.nonempty_support
  have hcOn : c.IsCycleOn (c.support:Set α) := by
    have e : (c.support:Set α)={i|c i≠i} := by ext i; simp [Equiv.Perm.mem_support]
    rw [e]
    exact hc.isCycleOn
  haveI : NeZero n := ⟨by omega⟩
  let f (i : Fin n) : α := (c^i.val) x
  have hinj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    have hh := (hcOn.pow_apply_eq_pow_apply hx).mp e
    rw [hcard, Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hh
    exact hh
  have hmov (i : Fin n) : c (f i)≠ f i :=
    Equiv.Perm.mem_support.mp (Equiv.Perm.pow_apply_mem_support.mpr hx)
  have hsame (i : Fin n) : σ (f i)=c (f i) := by
    rw [heq,Equiv.Perm.mul_apply, (hd (f i)).resolve_left (hmov i)]
  have hone : (1:Fin n).val=1 := by simp [Fin.val_one, Nat.mod_eq_of_lt (show 1<n by omega)]
  have step (i : Fin n) : f (i+1)=c (f i) := by
    unfold f
    rw [←Equiv.Perm.mul_apply, ←pow_succ']
    apply (hcOn.pow_apply_eq_pow_apply hx).mpr
    rw [hcard, Nat.ModEq, Fin.val_add, hone, Nat.mod_mod]
  have edge_step (i : Fin n) : G.Adj (f (i+1)) (f i) := by
    rw [step, ←hsame]
    exact hσ (f i) (by rw [hsame]; exact hmov i)
  let g : cycleGraph n →g G :=
    ⟨f, fun {a b} h => by
      rcases cycleGraph_adj'.mp h with h|h
      · have e : a-b=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : a=b+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact edge_step b
      · have e : b-a=(1:Fin n) := Fin.ext (h.trans hone.symm)
        have e' : b=a+1 := by
          have hh := sub_eq_iff_eq_add.mp e
          simpa [add_comm] using hh
        rw [e']
        exact (edge_step a).symm⟩
  have contains : cycleGraph n ⊑ G := ⟨⟨g,hinj⟩⟩
  obtain ⟨y,p,hp,hlen⟩ := (cycleGraph_isContained_iff h3).mp contains
  simpa only [hlen] using hcyc y p hp

lemma cycle_support_card {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsCycle) : p.support.toFinset.card=p.length := by
  have E : p.support.toFinset=p.dropLast.support.toFinset := by
    rw [←p.support_dropLast_concat hp.not_nil]
    ext x
    simp only [List.mem_toFinset,List.mem_append,List.mem_singleton]
    exact ⟨fun h=>h.elim id (fun e=>e ▸ p.dropLast.start_mem_support),Or.inl⟩
  have hn : p.dropLast.support.Nodup := by
    rw [p.support_dropLast hp.not_nil]
    exact hp.nodup_dropLast_support
  rw [E,List.toFinset_card_of_nodup hn,SimpleGraph.Walk.length_support,p.length_dropLast_add_one hp.not_nil]

end FluxPermCycle

end


end Astra2.BenzenoidOneInterior.Geometry
end

section
/- Exact public merged catacondensed helper adapted with original authors/credits,
source blob da5a685f45c503ac9cbaecb17279c101bb1cbfee. This is a private
mathematical proof dependency for the one-interior sector cycle parity. -/
namespace Astra2.BenzenoidOneInterior.Geometry
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1
open Finset
open scoped BigOperators SimpleGraph
namespace FluxHex
theorem primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    {u : Vertex} (p : (primalGraph H).Walk u u) (hp : p.IsCycle) :
    p.length%4=2 := by
  obtain ⟨P,hzero,eH,eV,eD⟩ := primal_potential hB p hp
  classical
  let S := selected H P
  have hsub : S⊆H := fun x hx => (Finset.mem_filter.mp hx).1
  have hverts : ∀ w : Vertex, w∈verts S ↔ w∈p.support :=
    selected_support_core p hp hcata P hzero (uniform_outside p P eH eV)
      (common_selected p lace_up lace_down P hzero eH eV eD)
  have hconn : (cellGraph.induce (S : Set Cell)).Connected :=
    FluxConnected.connected_colors cellGraph p (S : Set Cell)
      (fun w c => c ∈ cellsOf w)
      (fun w hw => (vert_iff S w).mp ((hverts w).mpr hw))
      (fun c hc => by
        let w : Vertex := (c.1,c.2,true)
        have he : c ∈ cellsOf w := by simp [w,cellsOf]
        exact ⟨w,(hverts w).mp ((vert_iff S w).mpr ⟨c,hc,he⟩),he⟩)
      (fun _ _ _ h1 h2 hn => cells_adj h1 h2 hn)
      (fun x y h => by
        obtain ⟨c,hc,hs⟩ := common_selected p lace_up lace_down P hzero eH eV eD x y h
        exact ⟨c,hs,(Finset.mem_inter.mp hc).1,(Finset.mem_inter.mp hc).2⟩)
  have hsub' : (S : Set Cell) ⊆ (H : Set Cell) := hsub
  have hacyc : (cellGraph.induce (S:Set Cell)).IsAcyclic :=
    (dual_acyclic H hB hcata).embedding (cellGraph.induceHomOfLE hsub')
  have hc := verts_card_tree_core cells_adj corners_card overlap_card S ⟨hconn,hacyc⟩
  have e : verts S=p.support.toFinset := by
    classical
    ext w
    simpa only [List.mem_toFinset] using hverts w
  rw [e, FluxPermCycle.cycle_support_card p hp] at hc
  omega

theorem finite_primal_cycle_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v ∈ verts H, (cellsOf v ∩ H).card ≤ 2)
    (u : verts H) (p : ((primalGraph H).induce (verts H:Set Vertex)).Walk u u)
    (hp : p.IsCycle) : p.length%4=2 := by
  classical
  let φ : (primalGraph H).induce (verts H:Set Vertex) →g primalGraph H :=
    ⟨Subtype.val, fun {_ _} h=>h⟩
  let q := p.map φ
  have hq : q.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hp
  simpa only [q,SimpleGraph.Walk.length_map] using primal_cycle_mod H hB hcata q hq

theorem actual_cycleType_mod (H : Finset Cell) (hB : IsBenzenoid H)
    (hcata : ∀ v∈verts H,(cellsOf v ∩ H).card≤2)
    (σ : Equiv.Perm (verts H))
    (hσ : ∀ i, σ i≠i → IsEdge H (σ i).val i.val) :
    ∀ n∈σ.cycleType,n%4=2 := by
  classical
  let G := (primalGraph H).induce (verts H:Set Vertex)
  exact FluxPermCycle.cycleType_mod_of_graph G (finite_primal_cycle_mod H hB hcata) σ
    (fun i hi => (primal_adj H (σ i).val i.val).mpr (hσ i hi))

end FluxHex


end Astra2.BenzenoidOneInterior.Geometry
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
/- Adapted signed permutation cycle identities from merged public catacondensed
proof da5a685f45c503ac9cbaecb17279c101bb1cbfee. This generalized determinant bound
allows arbitrary nonnegative real amplitudes and zero diagonal entries. -/
open Matrix Complex Finset
open Equiv
open scoped BigOperators
namespace Astra2.BenzenoidOneInterior.WeightedDet
lemma phase_power (n : ℕ) (hn : n % 4 = 2) :
    (Complex.I : ℂ)^n = -1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  simp [Complex.I_pow_four, Complex.I_sq]

lemma even_sign_power (n : ℕ) (hn : n % 4 = 2) :
    (-1 : ℂ)^n = 1 := by
  rw [show n=4*(n/4)+2 by omega, pow_add, pow_mul]
  norm_num

lemma sign_times_I (s : Multiset ℕ) (hs : ∀ n ∈ s, n%4=2) :
    (-1:ℂ)^(s.sum+s.card)*Complex.I^s.sum=1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons n s ih =>
    have hn := hs n (by simp)
    have hrest := ih (fun m hm => hs m (by simp [hm]))
    simp only [Multiset.sum_cons, Multiset.card_cons]
    rw [show n+s.sum+(s.card+1)=n+1+(s.sum+s.card) by omega,
      pow_add (-1:ℂ) (n+1) (s.sum+s.card),pow_succ (-1:ℂ) n,
      even_sign_power n hn,one_mul,pow_add Complex.I n s.sum,phase_power n hn]
    rw [show (-1:ℂ)*(-1)^(s.sum+s.card)*(-1*Complex.I^s.sum)=
      (-1)^(s.sum+s.card)*Complex.I^s.sum by ring,hrest]

lemma perm_sign_I {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Perm ι)
    (hs : ∀ n ∈ σ.cycleType, n%4=2) :
    (((Equiv.Perm.sign σ : ℤ) : ℂ)) * Complex.I ^ σ.support.card = 1 := by
  rw [← σ.sum_cycleType, Equiv.Perm.sign_of_cycleType]
  norm_num only [Units.val_pow_eq_pow_val, Int.cast_pow, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one]
  exact sign_times_I _ hs


noncomputable def weightedPhaseMatrix {ι : Type*} [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ) : Matrix ι ι ℂ := by
  classical
  exact fun i j => if i=j then (amp i j : ℂ)
    else if R i j then Complex.I*(amp i j:ℂ)*z i j else 0

noncomputable def signedTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (σ : Perm ι) :=
  (((Equiv.Perm.sign σ : ℤ):ℂ)) * ∏ i, M (σ i) i

theorem weighted_determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : ι → ι → Prop) (amp : ι → ι → ℝ) (z : ι → ι → ℂ)
    (ha : ∀ i j, 0 ≤ amp i j)
    (hz : ∀ i j, R i j → ‖z i j‖=1)
    (hcyc : ∀ σ : Perm ι, (∀ i, σ i≠i→R (σ i) i) →
      ∀ n ∈ σ.cycleType, n%4=2) :
    ‖(weightedPhaseMatrix R amp z).det‖ ≤
      ‖(weightedPhaseMatrix R amp (fun _ _=>1)).det‖ := by
  classical
  let M := weightedPhaseMatrix R amp z
  let N := weightedPhaseMatrix R amp (fun _ _=>1)
  let w (σ : Perm ι) : ℝ :=
    if ∀ i, σ i≠i→R (σ i) i then ∏ i, amp (σ i) i else 0
  have hw (σ : Perm ι) : 0 ≤ w σ := by
    unfold w
    split
    · exact Finset.prod_nonneg fun i _ => ha _ _
    · norm_num
  have hnorm (σ : Perm ι) : ‖signedTerm M σ‖ = ‖signedTerm N σ‖ := by
    unfold signedTerm
    rw [Complex.norm_mul, Complex.norm_mul, Complex.norm_prod, Complex.norm_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : σ i=i
    · simp [M,N,weightedPhaseMatrix,h]
    by_cases hr : R (σ i) i
    · simp [M,N,weightedPhaseMatrix,h,hr,Complex.norm_mul,hz _ _ hr]
    · simp [M,N,weightedPhaseMatrix,h,hr]
  have hzero (σ : Perm ι) : signedTerm N σ = (w σ:ℂ) := by
    by_cases H : ∀ i, σ i≠i→R (σ i) i
    · have hprod : (∏ i, N (σ i) i) =
          Complex.I^σ.support.card * ∏ i, (amp (σ i) i:ℂ) := by
        have hI : (∏ i : ι, if σ i=i then (1:ℂ) else Complex.I) =
            Complex.I^σ.support.card := by
          calc
            _ = ∏ i ∈ σ.support, (if σ i=i then (1:ℂ) else Complex.I) := by
              symm
              apply Finset.prod_subset (Finset.subset_univ _)
              intro i _ hi
              have he : σ i=i := by simpa [Equiv.Perm.mem_support] using hi
              simp [he]
            _ = _ := by
              rw [← Finset.prod_const]
              apply Finset.prod_congr rfl
              intro i hi
              have he : σ i≠i := Equiv.Perm.mem_support.mp hi
              simp [he]
        calc
          _ = ∏ i : ι, (if σ i=i then (1:ℂ) else Complex.I) * (amp (σ i) i:ℂ) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases h : σ i=i
            · simp [N,weightedPhaseMatrix,h]
            · simp [N,weightedPhaseMatrix,h,H i h]
          _ = _ := by rw [Finset.prod_mul_distrib,hI]
      rw [signedTerm,hprod,←mul_assoc,perm_sign_I σ (hcyc σ H),one_mul]
      rw [show w σ = ∏ i, amp (σ i) i from if_pos H]
      push_cast
      rfl
    · push_neg at H
      obtain ⟨i,hi,hr⟩ := H
      have hh : ¬∀ i, σ i≠i→R (σ i) i := fun e => hr (e i hi)
      have e : N (σ i) i=0 := by simp [N,weightedPhaseMatrix,hi,hr]
      have hp : (∏ j, N (σ j) j)=0 := Finset.prod_eq_zero (Finset.mem_univ i) e
      rw [signedTerm,hp,mul_zero]
      simp [w,hh]
  rw [show (weightedPhaseMatrix R amp z)=M by rfl,
      show (weightedPhaseMatrix R amp (fun _ _=>1))=N by rfl]
  rw [Matrix.det_apply', Matrix.det_apply']
  change ‖∑ σ, signedTerm M σ‖ ≤ ‖∑ σ, signedTerm N σ‖
  calc
    _ ≤ ∑ σ, ‖signedTerm M σ‖ := norm_sum_le _ _
    _ = ∑ σ, w σ := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [hnorm,hzero,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw σ)]
    _ = _ := by
      simp_rw [hzero]
      rw [← Complex.ofReal_sum,Complex.norm_real]
      exact (Real.norm_of_nonneg (Finset.sum_nonneg fun σ _=>hw σ)).symm

end Astra2.BenzenoidOneInterior.WeightedDet
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma physical_edge_symm {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : IsEdge H v u := by
  obtain ⟨h1,h2,h3⟩ := h
  exact ⟨h1.symm,by simpa [Finset.inter_comm] using h2,by simpa [Finset.inter_comm] using h3⟩

lemma physical_edge_opposite {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u.2.2≠v.2.2 := by
  rcases u with ⟨a,b,t⟩
  have hl : lace (a,b,t) v := ⟨h.1,h.2.1⟩
  cases t
  · rcases (lace_down a b v).mp hl with rfl|rfl|rfl <;> simp
  · rcases (lace_up a b v).mp hl with rfl|rfl|rfl <;> simp

noncomputable def phaseZ (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ℂ :=
  Complex.exp (Complex.I*(θ u v : ℂ))

lemma phaseZ_norm (θ : Vertex → Vertex → ℝ) (u v : Vertex) : ‖phaseZ θ u v‖=1 := by
  simp [phaseZ,Complex.norm_exp,Complex.mul_re]

lemma phaseZ_star (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v)
    (u v : Vertex) : star (phaseZ θ u v)=phaseZ θ v u := by
  rw [phaseZ,phaseZ,Complex.star_def,←Complex.exp_conj,hθ]
  congr 1
  simp [Complex.conj_I]

noncomputable def physicalAdj {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ := by
  classical
  exact fun i j=>if IsEdge H (f i) (f j) then phaseZ θ (f i) (f j) else 0

lemma physicalAdj_hermitian {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (f : ι → Vertex) :
    (physicalAdj H θ f).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply,physicalAdj]
  by_cases h : IsEdge H (f i) (f j)
  · rw [if_pos h,if_pos (physical_edge_symm h),phaseZ_star θ hθ]
  · have hh : ¬ IsEdge H (f j) (f i) := fun he=>h (physical_edge_symm he)
    rw [if_neg h,if_neg hh,star_zero]

lemma physicalAdj_same_color {ι : Type*} (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : physicalAdj H θ f i j=0 := by
  classical
  exact if_neg (fun h=>physical_edge_opposite h hc)

noncomputable def physicalShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  1+(Complex.I*(t:ℂ)) • physicalAdj H θ f

lemma physicalShift_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    physicalShift H θ f t = WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
      (fun i j=>if i=j then 1 else t) (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,Matrix.one_apply,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]
    · simp [physicalShift,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.one_apply,Matrix.add_apply,Matrix.smul_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

/- Source component BenzenoidSeparatedCycleEdgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Every cycle edge of an arbitrary physical hole-free cell set is incident
to a full elementary triangle on at least one side; in particular each
endpoint belongs to the same complete triangular face; this is the exact bridge criterion. -/
theorem dual_cycle_edge_has_full_triangle (H : Finset Cell) (hB : IsBenzenoid H)
    {u : ↑(H : Set Cell)} (c : (cellGraph.induce (H : Set Cell)).Walk u u) (hc : c.IsCycle)
    (x y : ↑(H : Set Cell)) (hadj : c.toSubgraph.Adj x y) :
    ∃ z : Vertex,cellsOf z⊆H ∧ x.val∈cellsOf z ∧ y.val∈cellsOf z := by
  classical
  let φ : cellGraph.induce (H : Set Cell) →g cellGraph :=
    ⟨Subtype.val, fun {_ _} h => h⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h => Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w ∈ (c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have HC (a b : ℤ) (hn : h a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a+1,b)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b-1,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eH,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b-1,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have VC (a b : ℤ) (hn : v a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a-1,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eV,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a-1,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have DC (a b : ℤ) (hn : d a b≠0) : ∃ z : Vertex,cellsOf z⊆H ∧ (a+1,b)∈cellsOf z ∧ (a,b+1)∈cellsOf z := by
    by_cases hU : cellsOf (a,b,true)⊆H
    · exact ⟨(a,b,true),hU,by simp [cellsOf],by simp [cellsOf]⟩
    · have hD : cellsOf (a,b,false)⊆H := by
        by_contra hD
        apply hn
        rw [←eD,Uout _ _ hU,Dout _ _ hD,add_zero]
      exact ⟨(a,b,false),hD,by simp [cellsOf],by simp [cellsOf]⟩
  have hpAdj : p.toSubgraph.Adj x.val y.val := by
    change (c.map φ).toSubgraph.Adj (φ x) (φ y)
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    exact ⟨x,y,hadj,rfl,rfl⟩
  obtain ⟨a,b,ha⟩ : ∃ a b, x.val=(a,b) := ⟨x.val.1,x.val.2,rfl⟩
  obtain ⟨i,j,hb⟩ : ∃ i j, y.val=(i,j) := ⟨y.val.1,y.val.2,rfl⟩
  rw [ha,hb] at hpAdj ⊢
  have H0 : flag p (a,b) (i,j)≠0 := (flag_nonzero p _ _).mpr hpAdj
  rcases (grid_neighbors a b i j).mp (p.toSubgraph.adj_sub hpAdj) with E|E|E|E|E|E
  · rw [E] at H0 ⊢
    exact HC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := HC (a-1) b (by simpa only [h,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    exact VC a b H0
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := VC a (b-1) (by simpa only [v,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E,flag_symm] at H0
    rw [E]
    obtain ⟨z,hz,h1,h2⟩ := DC a (b-1) (by simpa only [d,sub_add_cancel] using H0)
    exact ⟨z,hz,by simpa only [sub_add_cancel] using h2,h1⟩
  · rw [E] at H0 ⊢
    simpa only [sub_add_cancel] using DC (a-1) b (by simpa only [d,sub_add_cancel] using H0)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalBridgeV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Two disjoint complete elementary triangles are separated by an actual
cell-adjacency bridge when they are the only complete triangles of the
hole-free benzenoid. This uses the genuine finite F₂ fill, not a
heuristic enumeration or a statement about a surrogate graph. -/
theorem separated_two_triple_bridge (H : Finset Cell) (hB : IsBenzenoid H)
    (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hdisj : Disjoint (cellsOf u) (cellsOf v))
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=u ∨ w=v) :
    ∃ x y : ↑(H : Set Cell),x.val∈cellsOf u ∧ y.val∉cellsOf u ∧
      (cellGraph.induce (H : Set Cell)).Adj x y ∧
      (cellGraph.induce (H : Set Cell)).IsBridge s(x,y) ∧
      (∀ a : ↑(H : Set Cell),a.val∈cellsOf u →
        ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).Reachable x a) ∧
      (∀ b : ↑(H : Set Cell),b.val∈cellsOf v →
        ((cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}).Reachable y b) := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let A : Set ↑(H : Set Cell) := {x | x.val∈cellsOf u}
  let B : Set ↑(H : Set Cell) := {x | x.val∈cellsOf v}
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    exact Finset.disjoint_left.mp hdisj (show z.val∈cellsOf u from hz) (show z.val∈cellsOf v from hz')
  have hA : A.Nonempty := by
    obtain ⟨c,hc⟩ : (cellsOf u).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact ⟨⟨c,hu hc⟩,hc⟩
  have hBc : B.Nonempty := by
    obtain ⟨c,hc⟩ : (cellsOf v).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact ⟨⟨c,hv hc⟩,hc⟩
  have hAc (x y : ↑(H : Set Cell)) (hx : x∈A) (hy : y∈A) (hne : x≠y) : G.Adj x y :=
    sector_cells_adj hx hy (fun h=>hne (Subtype.ext h))
  have hBc' (x y : ↑(H : Set Cell)) (hx : x∈B) (hy : y∈B) (hne : x≠y) : G.Adj x y :=
    sector_cells_adj hx hy (fun h=>hne (Subtype.ext h))
  have hcy (z : ↑(H : Set Cell)) (p : G.Walk z z) (hp : p.IsCycle)
      (x y : ↑(H : Set Cell)) (had : p.toSubgraph.Adj x y) :
      (x∈A ∧ y∈A) ∨ (x∈B ∧ y∈B) := by
    obtain ⟨w,hw,hx,hy⟩ := dual_cycle_edge_has_full_triangle H hB p hp x y had
    rcases huniq w hw with rfl|rfl
    · exact Or.inl ⟨hx,hy⟩
    · exact Or.inr ⟨hx,hy⟩
  exact Astra2.BenzenoidSeparated.bridge_separates_complete_cores G hB.2.1 A B hAB hA hBc hAc hBc' hcy

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedComponentCellsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

noncomputable def componentCells (H : Finset Cell) (G : SimpleGraph ↑(H : Set Cell))
    (x : ↑(H : Set Cell)) : Finset Cell := by
  classical
  exact H.filter (fun c=>∃ h : c∈H,G.Reachable x ⟨c,h⟩)

lemma mem_componentCells {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    {x : ↑(H : Set Cell)} {c : Cell} :
    c∈componentCells H G x ↔ ∃ h : c∈H,G.Reachable x ⟨c,h⟩ := by
  classical
  simp only [componentCells,Finset.mem_filter]
  constructor
  · exact And.right
  · intro h; exact ⟨h.choose,h⟩

lemma componentCells_connected {H : Finset Cell} {G : SimpleGraph ↑(H : Set Cell)}
    (hle : G≤cellGraph.induce (H : Set Cell)) (x : ↑(H : Set Cell)) :
    (cellGraph.induce (componentCells H G x : Set Cell)).Connected := by
  classical
  let C := G.connectedComponentMk x
  let f : C.toSimpleGraph →g cellGraph.induce (componentCells H G x : Set Cell) :=
    ⟨fun z=>⟨z.val.val,mem_componentCells.mpr ⟨z.val.property,
        (SimpleGraph.ConnectedComponent.exact z.property).symm⟩⟩,
      fun {_ _} h=>hle h⟩
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨h,hh⟩ := mem_componentCells.mp z.property
    let a : C := ⟨⟨z.val,h⟩,SimpleGraph.ConnectedComponent.sound hh.symm⟩
    exact ⟨a,Subtype.ext rfl⟩
  exact SimpleGraph.Connected.map f hf C.connected_toSimpleGraph

/-- Two genuine reachability components after cutting a bridge partition
the actual finite cell set, with only the original bridge crossing. -/
theorem bridge_cells_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (x y : ↑(H : Set Cell)) (hxy : (cellGraph.induce (H : Set Cell)).Adj x y)
    (hbr : (cellGraph.induce (H : Set Cell)).IsBridge s(x,y)) :
    let G := (cellGraph.induce (H : Set Cell)).deleteEdges {s(x,y)}
    let L := componentCells H G x
    let R := componentCells H G y
    L.Nonempty ∧ R.Nonempty ∧ Disjoint L R ∧ L∪R=H ∧
    (cellGraph.induce (L : Set Cell)).Connected ∧
    (cellGraph.induce (R : Set Cell)).Connected ∧
    (∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=x.val ∧ d=y.val) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let G' := G.deleteEdges {s(x,y)}
  let L := componentCells H G' x
  let R := componentCells H G' y
  have hnr : ¬ G'.Reachable x y := SimpleGraph.isBridge_iff.mp hbr
  have hx : x.val∈L := mem_componentCells.mpr ⟨x.property,SimpleGraph.Reachable.rfl⟩
  have hy : y.val∈R := mem_componentCells.mpr ⟨y.property,SimpleGraph.Reachable.rfl⟩
  have hd : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro c hl hr
    obtain ⟨hc,hl⟩ := mem_componentCells.mp hl
    obtain ⟨hc',hr⟩ := mem_componentCells.mp hr
    exact hnr (hl.trans hr.symm)
  have he : L∪R=H := by
    ext z
    simp only [Finset.mem_union]
    change (z∈componentCells H G' x ∨ z∈componentCells H G' y) ↔ z∈H
    simp only [mem_componentCells]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hz
      rcases Astra2.BenzenoidSeparated.two_sides_after_delete G hB.2.1 x y ⟨z,hz⟩ with hl|hr
      · exact Or.inl ⟨hz,hl⟩
      · exact Or.inr ⟨hz,hr⟩
  refine ⟨⟨x.val,hx⟩,⟨y.val,hy⟩,hd,he,
    componentCells_connected (SimpleGraph.deleteEdges_le _) x,
    componentCells_connected (SimpleGraph.deleteEdges_le _) y,?_⟩
  intro c hc d hd' had
  obtain ⟨h1,hc'⟩ := mem_componentCells.mp hc
  obtain ⟨h2,hd''⟩ := mem_componentCells.mp hd'
  have heq : s((⟨c,h1⟩ : ↑(H : Set Cell)),⟨d,h2⟩)=s(x,y) := by
    by_contra hn
    have hh : G'.Adj ⟨c,h1⟩ ⟨d,h2⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨had,by simpa using hn⟩
    exact hnr (hc'.trans (hh.reachable.trans hd''.symm))
  rcases Sym2.eq_iff.mp heq with heq|heq
  · exact ⟨congrArg Subtype.val heq.1,congrArg Subtype.val heq.2⟩
  · have hc_eq : c=y.val := congrArg Subtype.val heq.1
    exact False.elim (Finset.disjoint_left.mp hd (hc_eq ▸ hc) hy)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedHoleFreeV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- At least one of the two forward lattice neighbors of a cell maximal
in its first coordinate lies outside the original union when at most
one physical adjacency crosses the partition. -/
theorem partition_has_outside_neighbor (H L R : Finset Cell) (hunion : L∪R=H)
    (hR : R.Nonempty) (a b : Cell)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    ∃ c∈R,∃ d, d∉H ∧ cellGraph.Adj c d := by
  classical
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image R Prod.fst hR
  obtain ⟨i,j⟩ := c
  let d1 : Cell := (i+1,j)
  let d2 : Cell := (i+1,j-1)
  have he1 : cellGraph.Adj (i,j) d1 := by simp [d1,grid_neighbors]
  have he2 : cellGraph.Adj (i,j) d2 := by simp [d2,grid_neighbors]
  have hn1 : d1∉R := fun h=>by have hh:=hmax d1 h;dsimp [d1] at hh;omega
  have hn2 : d2∉R := fun h=>by have hh:=hmax d2 h;dsimp [d2] at hh;omega
  by_cases h1 : d1∈H
  · by_cases h2 : d2∈H
    · have hL1 : d1∈L := (Finset.mem_union.mp (hunion.symm ▸ h1)).resolve_right hn1
      have hL2 : d2∈L := (Finset.mem_union.mp (hunion.symm ▸ h2)).resolve_right hn2
      have hh1 := (hcross d1 hL1 (i,j) hc he1.symm).1
      have hh2 := (hcross d2 hL2 (i,j) hc he2.symm).1
      have hh := congrArg Prod.snd (hh1.trans hh2.symm)
      dsimp [d1,d2] at hh
      omega
    · exact ⟨(i,j),hc,d2,h2,he2⟩
  · exact ⟨(i,j),hc,d1,h1,he1⟩

/-- Both sides of a single-bridge partition of a hole-free finite
benzenoid are themselves hole-free. The complement connectivity uses
an actual outward lattice edge, not a planar picture assumption. -/
theorem bridge_partition_hole_free (H L R : Finset Cell) (hB : IsBenzenoid H)
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (hL : L.Nonempty) (hR : R.Nonempty)
    (hLc : (cellGraph.induce (L : Set Cell)).Connected)
    (hRc : (cellGraph.induce (R : Set Cell)).Connected)
    (a b : Cell) (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d→c=a∧d=b) :
    IsBenzenoid L ∧ IsBenzenoid R := by
  classical
  have hrev : ∀ c∈R,∀ d∈L,cellGraph.Adj c d→c=b∧d=a := by
    intro c hc d hd he
    exact (hcross d hd c hc he.symm).symm
  obtain ⟨c,hc,d,hd,he⟩ := partition_has_outside_neighbor H L R hunion hR a b hcross
  obtain ⟨c',hc',d',hd',he'⟩ := partition_has_outside_neighbor H R L
    (by rwa [Finset.union_comm]) hL b a hrev
  have hCL : (L : Set Cell)ᶜ=(R : Set Cell)∪(H : Set Cell)ᶜ := by
    ext z
    have hu : z∈H ↔ z∈L∨z∈R := by rw [←hunion,Finset.mem_union]
    have hn : ¬(z∈L ∧ z∈R) := fun h=>Finset.disjoint_left.mp hdisj h.1 h.2
    change z∉L ↔ z∈R ∨ z∉H
    tauto
  have hCR : (R : Set Cell)ᶜ=(L : Set Cell)∪(H : Set Cell)ᶜ := by
    ext z
    have hu : z∈H ↔ z∈L∨z∈R := by rw [←hunion,Finset.mem_union]
    have hn : ¬(z∈L ∧ z∈R) := fun h=>Finset.disjoint_left.mp hdisj h.1 h.2
    change z∉R ↔ z∈L ∨ z∉H
    tauto
  refine ⟨⟨hL,hLc,?_⟩,⟨hR,hRc,?_⟩⟩
  · rw [hCL]
    exact SimpleGraph.connected_induce_union hRc.preconnected hB.2.2.preconnected hc hd he
  · rw [hCR]
    exact SimpleGraph.connected_induce_union hLc.preconnected hB.2.2.preconnected hc' hd' he'

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidSeparatedPhysicalPortsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

theorem bridge_vertices_inter (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L) (hb : b∈R)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    verts L∩verts R=corners a∩corners b := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hl,hr⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hl
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hr
    have hne : c≠d := fun e=>Finset.disjoint_left.mp hdisj hc (e.symm ▸ hd)
    obtain ⟨rfl,rfl⟩ := hcross c hc d hd (sector_cells_adj hcu hdu hne)
    exact ⟨hcu,hdu⟩
  · rintro ⟨h1,h2⟩
    exact ⟨(vert_iff _ _).mpr ⟨a,ha,h1⟩,(vert_iff _ _).mpr ⟨b,hb,h2⟩⟩

lemma neighboring_corners_lace {a b : Cell} (he : cellGraph.Adj a b)
    {u v : Vertex} (hu : u∈corners a∩corners b) (hv : v∈corners a∩corners b)
    (hne : u≠v) : lace u v := by
  have R (i j : ℤ) (hu : u∈corners (i,j)∩corners (i+1,j))
      (hv : v∈corners (i,j)∩corners (i+1,j)) : lace u v := by
    rw [corner_inter_right] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i j _).mpr (Or.inr (Or.inl rfl))
    · exact lace_symm ((lace_up i j _).mpr (Or.inr (Or.inl rfl)))
    · exact False.elim (hne rfl)
  have U (i j : ℤ) (hu : u∈corners (i,j)∩corners (i,j+1))
      (hv : v∈corners (i,j)∩corners (i,j+1)) : lace u v := by
    rw [corner_inter_up] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i j _).mpr (Or.inr (Or.inr rfl))
    · exact lace_symm ((lace_up i j _).mpr (Or.inr (Or.inr rfl)))
    · exact False.elim (hne rfl)
  have D (i j : ℤ) (hu : u∈corners (i,j)∩corners (i+1,j-1))
      (hv : v∈corners (i,j)∩corners (i+1,j-1)) : lace u v := by
    rw [corner_inter_diag] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact False.elim (hne rfl)
    · exact (lace_up i (j-1) _).mpr (Or.inl rfl)
    · exact lace_symm ((lace_up i (j-1) _).mpr (Or.inl rfl))
    · exact False.elim (hne rfl)
  obtain ⟨i,j⟩ := a
  obtain ⟨k,l⟩ := b
  rcases (grid_neighbors i j k l).mp he with H|H|H|H|H|H <;> rw [H] at hu hv
  · exact R i j hu hv
  · exact R (i-1) j (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)
  · exact U i j hu hv
  · exact U i (j-1) (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)
  · exact D i j hu hv
  · exact D (i-1) (j+1) (by simpa [Finset.inter_comm] using hu) (by simpa [Finset.inter_comm] using hv)

/-- The only overlap consists of the two vertices of one actual physical
edge, present on both sides. -/
theorem bridge_two_physical_ports (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L) (hb : b∈R) (he : cellGraph.Adj a b)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b) :
    ∃ u v : Vertex,u≠v ∧ verts L∩verts R={u,v} ∧ IsEdge L u v ∧ IsEdge R u v := by
  classical
  have hc := overlap_card a b he
  obtain ⟨u,v,hne,hset⟩ := Finset.card_eq_two.mp hc
  have hu : u∈corners a∩corners b := by rw [hset];simp
  have hv : v∈corners a∩corners b := by rw [hset];simp
  have hl := neighboring_corners_lace he hu hv hne
  have hua := (corner_iff _ _).mp (Finset.mem_inter.mp hu).1
  have hva := (corner_iff _ _).mp (Finset.mem_inter.mp hv).1
  have hub := (corner_iff _ _).mp (Finset.mem_inter.mp hu).2
  have hvb := (corner_iff _ _).mp (Finset.mem_inter.mp hv).2
  exact ⟨u,v,hne,(bridge_vertices_inter L R hdisj a b ha hb hcross).trans hset,
    ⟨hl.1,hl.2,⟨a,Finset.mem_inter.mpr ⟨hua,hva⟩,ha⟩⟩,
    ⟨hl.1,hl.2,⟨b,Finset.mem_inter.mpr ⟨hub,hvb⟩,hb⟩⟩⟩

/-- An edge in the original union can only connect vertices in a single
side. There is no hidden cross-edge bypassing the two physical ports. -/
theorem bridge_original_edge_cover (H L R : Finset Cell) (hunion : L∪R=H) (u v : Vertex) :
    IsEdge H u v ↔ IsEdge L u v ∨ IsEdge R u v := by
  rw [←hunion]
  constructor
  · rintro ⟨h1,h2,c,hc,hunion'⟩
    rcases Finset.mem_union.mp hunion' with hl|hr
    · exact Or.inl ⟨h1,h2,⟨c,hc,hl⟩⟩
    · exact Or.inr ⟨h1,h2,⟨c,hc,hr⟩⟩
  · rintro (⟨h1,h2,c,hc,hl⟩|⟨h1,h2,c,hc,hr⟩)
    · exact ⟨h1,h2,⟨c,hc,Finset.mem_union.mpr (Or.inl hl)⟩⟩
    · exact ⟨h1,h2,⟨c,hc,Finset.mem_union.mpr (Or.inr hr)⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortNeighborsV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- At each corner of an original cell exactly two of the three lattice
neighbors belong to that single hexagon. -/
theorem singleton_corner_neighbors (c : Cell) (u : Vertex) (hu : c∈cellsOf u) :
    ∃ v w : Vertex,v≠w ∧ (∀ z,IsEdge {c} u z ↔ z=v∨z=w) := by
  rcases u with ⟨a,b,t⟩
  cases t
  · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · refine ⟨(a,b,true),(a+1,b,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,true),(a,b+1,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b+1,true),(a+1,b,true),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_down,cellsOf,Prod.mk.injEq] <;> omega
  · simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · refine ⟨(a,b-1,false),(a-1,b,false),by simp,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,false),(a,b-1,false),by simp <;> omega,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega
    · refine ⟨(a,b,false),(a-1,b,false),by simp <;> omega,?_⟩
      intro z;rcases z with ⟨i,j,s⟩;cases s <;>
        simp_all [edge_singleton_lace_iff,lace_up,cellsOf,Prod.mk.injEq] <;> omega

/-- The actual incidence of a shared corner on one side derives
exclusively from its original distinguished bridge cell. -/
theorem bridge_shared_vertex_edge_iff (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (hu : u∈verts R) :
    IsEdge L u v ↔ IsEdge {a} u v := by
  constructor
  · rintro ⟨h1,h2,c,hc,hcl⟩
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
    have hne : c≠d := fun e=>Finset.disjoint_left.mp hdisj hcl (e.symm ▸ hd)
    have h := (hcross c hcl d hd (sector_cells_adj (Finset.mem_inter.mp hc).1 hdu hne)).1
    exact ⟨h1,h2,⟨c,hc,Finset.mem_singleton.mpr h⟩⟩
  · rintro ⟨h1,h2,c,hc,hcl⟩
    exact ⟨h1,h2,⟨c,hc,(Finset.mem_singleton.mp hcl).symm ▸ ha⟩⟩

/-- At each shared physical port there is exactly one internal edge
coupling to the region after the common edge is removed. -/
theorem bridge_port_unique_internal_neighbor (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (hu : u∈verts R)
    (he : IsEdge L u v) (hports : verts L∩verts R={u,v}) :
    ∃ w : Vertex,w∈verts L ∧ w∉verts R ∧
      (∀ z,IsEdge L u z ↔ z=v∨z=w) := by
  have H := bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u v hu
  have he' := H.mp he
  obtain ⟨x,y,hne,hN⟩ := singleton_corner_neighbors a u
    ((edge_singleton_lace_iff a u v).mp he').2.1
  have hh := (hN v).mp he'
  have H' : ∃ w : Vertex,w≠v ∧ ∀ z,IsEdge {a} u z↔z=v∨z=w := by
    rcases hh with rfl|rfl
    · exact ⟨y,hne.symm,hN⟩
    · exact ⟨x,hne,fun z=>by rw [hN z,or_comm]⟩
  obtain ⟨w,hw,hW⟩ := H'
  have hew : IsEdge L u w := (bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u w hu).mpr
    ((hW w).mpr (Or.inr rfl))
  have hwL : w∈verts L := by
    obtain ⟨c,hc,hcl⟩ := hew.2.2
    exact (vert_iff _ _).mpr ⟨c,hcl,(Finset.mem_inter.mp hc).2⟩
  have hwR : w∉verts R := by
    intro h
    have hm : w∈verts L∩verts R := Finset.mem_inter.mpr ⟨hwL,h⟩
    rw [hports,Finset.mem_insert,Finset.mem_singleton] at hm
    exact hm.elim (fun h=>hew.1 h.symm) hw
  exact ⟨w,hwL,hwR,fun z=>(bridge_shared_vertex_edge_iff L R hdisj a b ha hcross u z hu).trans (hW z)⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgePortAwayCoreV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A shared vertex cannot be a complete elementary triangle in either
side, because it is incident to a cell of the other side. -/
theorem shared_not_side_triple (L R : Finset Cell) (hdisj : Disjoint L R)
    (u : Vertex) (hu : u∈verts R) :
    ¬cellsOf u⊆L := by
  obtain ⟨c,hc,hcu⟩ := (vert_iff R u).mp hu
  exact fun h=>Finset.disjoint_left.mp hdisj (h hcu) hc

/-- If a port shared across two disjoint physical regions neighbored an
interior center of one side, then all three cells of the port would be in
the original union. -/
theorem shared_neighbor_of_triple_is_original_triple (H L R : Finset Cell)
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (o u : Vertex) (ho : cellsOf o⊆L) (hu : u∈verts R) (he : IsEdge L o u) :
    cellsOf u⊆H := by
  classical
  obtain ⟨c,hc,hcu⟩ := (vert_iff R u).mp hu
  let M := cellsOf o∩cellsOf u
  have hcM : c∉M := fun h=>Finset.disjoint_left.mp hdisj (ho ((Finset.mem_inter.mp h).1)) hc
  have hcard : (insert c M).card=3 := by
    rw [Finset.card_insert_of_notMem hcM]
    change M.card+1=3
    rw [show M.card=2 from he.2.1]
  have hsub : insert c M⊆cellsOf u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact hcu
    · exact (Finset.mem_inter.mp hw).2
  have heq : insert c M=cellsOf u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard,cells_card])
  rw [←heq,←hunion]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl|hz
  · exact Finset.mem_union.mpr (Or.inr hc)
  · exact Finset.mem_union.mpr (Or.inl (ho (Finset.mem_inter.mp hz).1))

/-- The actual bridge port is neither a center nor a spoke terminal of
either one-interior body when the two original interior triples are
both strictly on their own sides. -/
theorem shared_port_away_from_left_core {H L R : Finset Cell} {a b : ℤ} {s : Bool}
    (hunion : L∪R=H) (hdisj : Disjoint L R)
    (p : SectorPartition (coreCells a b s) L)
    (ho : cellsOf (a,b,s)⊆L) (o' : Vertex) (ho' : cellsOf o'⊆R)
    (huniq : ∀ w : Vertex,cellsOf w⊆H → w=(a,b,s)∨w=o')
    (u : Vertex) (huL : u∈verts L) (huR : u∈verts R) :
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k := by
  have hnotleft := shared_not_side_triple L R hdisj u huR
  have hnotright := shared_not_side_triple R L hdisj.symm u huL
  have hn1 : u≠(a,b,s) := fun h=>hnotleft (h.symm ▸ ho)
  have hn2 : u≠o' := fun h=>hnotright (h.symm ▸ ho')
  refine ⟨hn1,?_⟩
  intro k hk
  have he : IsEdge L (a,b,s) u := (actual_center_neighbors p _).mpr ⟨k,hk⟩
  exact (huniq u (shared_neighbor_of_triple_is_original_triple H L R hunion hdisj _ u ho huR he)).elim hn1 hn2

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeGlobalEquivV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def bridgeInterior (R : Finset Cell) (u v : Vertex) :=
  {z : verts R // z.val≠u ∧ z.val≠v}

noncomputable instance bridgeInterior_fintype (R : Finset Cell) (u v : Vertex) :
    Fintype (bridgeInterior R u v) := by
  classical
  unfold bridgeInterior
  infer_instance

instance bridgeInterior_decEq (R : Finset Cell) (u v : Vertex) :
    DecidableEq (bridgeInterior R u v) := by
  unfold bridgeInterior
  infer_instance

lemma bridge_verts_cover (H L R : Finset Cell) (hunion : L∪R=H) (z : Vertex) :
    z∈verts H ↔ z∈verts L∨z∈verts R := by
  constructor
  · intro hz
    obtain ⟨c,hc,hcz⟩ := (vert_iff H z).mp hz
    rw [←hunion,Finset.mem_union] at hc
    exact hc.imp (fun h=>(vert_iff L z).mpr ⟨c,h,hcz⟩) (fun h=>(vert_iff R z).mpr ⟨c,h,hcz⟩)
  · rintro (hz|hz)
    · obtain ⟨c,hc,hcz⟩ := (vert_iff L z).mp hz
      exact (vert_iff H z).mpr ⟨c,hunion ▸ Finset.mem_union.mpr (Or.inl hc),hcz⟩
    · obtain ⟨c,hc,hcz⟩ := (vert_iff R z).mp hz
      exact (vert_iff H z).mpr ⟨c,hunion ▸ Finset.mem_union.mpr (Or.inr hc),hcz⟩

lemma bridgeInternal_not_left {L R : Finset Cell} {u v : Vertex}
    (hports : verts L∩verts R={u,v}) (z : bridgeInterior R u v) : z.val.val∉verts L := by
  intro h
  have hh : z.val.val∈verts L∩verts R := Finset.mem_inter.mpr ⟨h,z.val.property⟩
  rw [hports,Finset.mem_insert,Finset.mem_singleton] at hh
  exact hh.elim z.property.1 z.property.2

noncomputable def bridgeGlobalVertex (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) : (verts L ⊕ bridgeInterior R u v) → verts H :=
  fun i=>match i with
  | .inl z=>⟨z.val,(bridge_verts_cover H L R hunion _).mpr (Or.inl z.property)⟩
  | .inr z=>⟨z.val.val,(bridge_verts_cover H L R hunion _).mpr (Or.inr z.val.property)⟩

lemma bridgeGlobalVertex_bijective (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) :
    Function.Bijective (bridgeGlobalVertex H L R hunion u v) := by
  classical
  constructor
  · intro x y he
    have hh := congrArg Subtype.val he
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext hh)
    · exact False.elim (bridgeInternal_not_left hports y (hh ▸ x.property))
    · exact False.elim (bridgeInternal_not_left hports x (hh.symm ▸ y.property))
    · exact congrArg Sum.inr (Subtype.ext (Subtype.ext hh))
  · intro z
    by_cases hz : z.val∈verts L
    · exact ⟨.inl ⟨z.val,hz⟩,Subtype.ext rfl⟩
    · have hR := ((bridge_verts_cover H L R hunion _).mp z.property).resolve_left hz
      have hn (w : Vertex) (hw : w∈({u,v}:Finset Vertex)) : z.val≠w := by
        intro h
        have hmem : w∈verts L := (Finset.mem_inter.mp (hports.symm ▸ hw)).1
        exact hz (h.symm ▸ hmem)
      exact ⟨.inr ⟨⟨z.val,hR⟩,hn u (by simp),hn v (by simp)⟩,Subtype.ext rfl⟩

noncomputable def bridgeGlobalEquiv (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) :
    (verts L ⊕ bridgeInterior R u v) ≃ verts H :=
  Equiv.ofBijective _ (bridgeGlobalVertex_bijective H L R hunion u v hports)

lemma edge_vertices_mem {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) :
    u∈verts H ∧ v∈verts H := by
  obtain ⟨_,_,c,hc,hh⟩ := h
  exact ⟨(vert_iff _ _).mpr ⟨c,hh,(Finset.mem_inter.mp hc).1⟩,
    (vert_iff _ _).mpr ⟨c,hh,(Finset.mem_inter.mp hc).2⟩⟩

/-- Edges wholly on the left side are exactly its original physical
edges; an edge from the other side would have both port endpoints. -/
theorem bridge_left_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v}) (he : IsEdge L u v)
    (a b : Vertex) (ha : a∈verts L) (hb : b∈verts L) :
    IsEdge H a b ↔ IsEdge L a b := by
  classical
  rw [bridge_original_edge_cover H L R hunion a b]
  constructor
  · rintro (h|h)
    · exact h
    · obtain ⟨ha',hb'⟩ := edge_vertices_mem h
      have hA := Finset.mem_inter.mpr ⟨ha,ha'⟩
      have hB := Finset.mem_inter.mpr ⟨hb,hb'⟩
      rw [hports,Finset.mem_insert,Finset.mem_singleton] at hA hB
      rcases hA with rfl|rfl <;> rcases hB with rfl|rfl
      · exact False.elim (h.1 rfl)
      · exact he
      · exact physical_edge_symm he
      · exact False.elim (h.1 rfl)
  · exact Or.inl

theorem bridge_right_internal_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v})
    (a b : bridgeInterior R u v) :
    IsEdge H a.val.val b.val.val ↔ IsEdge R a.val.val b.val.val := by
  rw [bridge_original_edge_cover H L R hunion]
  constructor
  · rintro (h|h)
    · exact False.elim (bridgeInternal_not_left hports a (edge_vertices_mem h).1)
    · exact h
  · exact Or.inr

theorem bridge_cross_edge_iff (H L R : Finset Cell) (hunion : L∪R=H)
    (u v : Vertex) (hports : verts L∩verts R={u,v})
    (a : verts L) (b : bridgeInterior R u v) :
    IsEdge H a.val b.val.val ↔ IsEdge R a.val b.val.val := by
  rw [bridge_original_edge_cover H L R hunion]
  constructor
  · rintro (h|h)
    · exact False.elim (bridgeInternal_not_left hports b (edge_vertices_mem h).2)
    · exact h
  · exact Or.inr

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
def bridgePortVertex (u v : Vertex) : Fin 2 → Vertex := ![u,v]
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Source component BenzenoidBridgeActualNeighborsV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Actual distinct-colour internal neighbor certificate at the two
shared ports of the original bridge component. -/
theorem bridge_two_port_neighbor_data (L R : Finset Cell) (hdisj : Disjoint L R)
    (a b : Cell) (ha : a∈L)
    (hcross : ∀ c∈L,∀ d∈R,cellGraph.Adj c d → c=a ∧ d=b)
    (u v : Vertex) (huR : u∈verts R) (hvR : v∈verts R)
    (he : IsEdge L u v) (hports : verts L∩verts R={u,v}) :
    ∃ e : Fin 2 → bridgeInterior L u v,
      (∀ j z,IsEdge L z.val.val (bridgePortVertex u v j) ↔ z=e j) ∧
      (e 0).val.val.2.2≠(e 1).val.val.2.2 := by
  classical
  obtain ⟨x,hxL,hxR,hx⟩ := bridge_port_unique_internal_neighbor L R hdisj a b ha hcross
    u v huR he hports
  obtain ⟨y,hyL,hyR,hy⟩ := bridge_port_unique_internal_neighbor L R hdisj a b ha hcross
    v u hvR (physical_edge_symm he) (by rw [hports];ext z;simp [or_comm])
  have ex : IsEdge L u x := (hx x).mpr (Or.inr rfl)
  have ey : IsEdge L v y := (hy y).mpr (Or.inr rfl)
  let x' : bridgeInterior L u v := ⟨⟨x,hxL⟩,
    fun h=>ex.1 h.symm,fun h=>hxR (by change x=v at h;rw [h];exact hvR)⟩
  let y' : bridgeInterior L u v := ⟨⟨y,hyL⟩,
    fun h=>hyR (by change y=u at h;rw [h];exact huR),fun h=>ey.1 h.symm⟩
  let e : Fin 2 → bridgeInterior L u v := ![x',y']
  have h0 (z : bridgeInterior L u v) : IsEdge L z.val.val u ↔ z=x' := by
    constructor
    · intro h
      rcases (hx z.val.val).mp (physical_edge_symm h) with h|h
      · exact False.elim (z.property.2 h)
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl; exact physical_edge_symm ex
  have h1 (z : bridgeInterior L u v) : IsEdge L z.val.val v ↔ z=y' := by
    constructor
    · intro h
      rcases (hy z.val.val).mp (physical_edge_symm h) with h|h
      · exact False.elim (z.property.1 h)
      · exact Subtype.ext (Subtype.ext h)
    · rintro rfl; exact physical_edge_symm ey
  refine ⟨e,?_,?_⟩
  · intro j z
    fin_cases j
    · exact h0 z
    · exact h1 z
  · change x.2.2≠y.2.2
    have hu := physical_edge_opposite ex
    have hv := physical_edge_opposite ey
    have huv := physical_edge_opposite he
    cases Hx : x.2.2 <;> cases Hy : y.2.2 <;> cases Hu : u.2.2 <;> cases Hv : v.2.2 <;> simp_all

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior

open scoped Matrix ComplexOrder

/-- Exact general block determinant with the actual nonsingular inverse. -/
theorem det_sector_schur {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (D : Matrix m m ℂ)
    (B : Matrix m n ℂ) (C : Matrix n m ℂ) (A : Matrix n n ℂ)
    (hD : IsUnit D) :
    (Matrix.fromBlocks D B C A).det = D.det * (A - C*D⁻¹*B).det := by
  letI : Invertible D := hD.invertible
  rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]

/-- The actual lower-right inverse block of a unit-diagonal bipartite block matrix. -/
theorem inverse_opposite_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (h : IsUnit (1-C*B : Matrix n n ℂ)) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ))⁻¹)
        (Sum.inr i) (Sum.inr j) = ((1-C*B : Matrix n n ℂ)⁻¹) i j := by
  letI : Invertible (1 : Matrix m m ℂ) := invertibleOne
  letI : Invertible (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) :=
    (show IsUnit (1-C*(⅟(1 : Matrix m m ℂ))*B : Matrix n n ℂ) by simpa using h).invertible
  letI := Matrix.fromBlocks₁₁Invertible (1 : Matrix m m ℂ) B C (1 : Matrix n n ℂ)
  rw [← Matrix.invOf_eq_nonsing_inv, Matrix.invOf_fromBlocks₁₁_eq]
  simp [Matrix.invOf_eq_nonsing_inv]

/-- The Schur complement of I+i t times the physical bipartite adjacency. -/
lemma bipartite_schur_eq_gram {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (t : ℝ) :
    (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) =
    1+t^2 • (Cᴴ*C) := by
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h : (Complex.I*(t:ℂ))*(Complex.I*(t:ℂ)) = -((t^2:ℝ):ℂ) := by
    push_cast
    calc
      _ = Complex.I^2*(t:ℂ)^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [h,neg_smul,sub_neg_eq_add]
  rfl

theorem actual_internal_inverse_block {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (C : Matrix m n ℂ) (t : ℝ) (i j : n) :
    ((Matrix.fromBlocks (1 : Matrix m m ℂ) ((Complex.I*(t:ℂ)) • C)
        ((Complex.I*(t:ℂ)) • Cᴴ) (1 : Matrix n n ℂ))⁻¹)
      (Sum.inr i) (Sum.inr j) =
    ((1+t^2 • (Cᴴ*C) : Matrix n n ℂ)⁻¹) i j := by
  have hS := bipartite_schur_eq_gram C t
  have hp : (t^2 • (Cᴴ*C)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t)
  have he : (1+t^2 • (Cᴴ*C) : Matrix n n ℂ).PosDef :=
    Matrix.PosDef.one.add_posSemidef hp
  have hu : IsUnit (1-(Complex.I*(t:ℂ)) • Cᴴ * ((Complex.I*(t:ℂ)) • C) : Matrix n n ℂ) := hS ▸ he.isUnit
  rw [inverse_opposite_block _ _ hu, hS]


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

lemma scalar_contraction_bound (a c b : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (ha1 : a ≤ 1) (hc1 : c ≤ 1)
    (hbc : b^2 ≤ a*c) (hcomp : b^2 ≤ (1-a)*(1-c)) :
    b ≤ 1/2 ∧ b^2 ≤ a ∧ b^2 ≤ c := by
  have hs : b^2 ≤ (1/2:ℝ)^2 := by
    by_cases h : a+c ≤ 1
    · have h' := mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 1+a+c)
      nlinarith only [hbc,h',sq_nonneg (a-c)]
    · have hsum : (1-a)+(1-c) ≤ 1 := by linarith
      have h' := mul_nonneg (sub_nonneg.mpr hsum) (by linarith : 0 ≤ 1+(1-a)+(1-c))
      nlinarith only [hcomp,h',sq_nonneg ((1-a)-(1-c))]
  have hh : b ≤ 1/2 := by
    by_contra hn
    have hpos : 0 < (b-1/2)*(b+1/2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith only [hs,hpos]
  exact ⟨hh,hbc.trans (by simpa using mul_le_mul_of_nonneg_left hc1 ha),
    hbc.trans (by simpa using mul_le_mul_of_nonneg_right ha1 hc)⟩

lemma psd_two_offdiag_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosSemidef) :
    ‖A 0 1‖^2 ≤ (A 0 0).re * (A 1 1).re := by
  have h0 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).2
  change (A 0 0).im = 0 at h0
  change (A 1 1).im = 0 at h1
  have hd : 0 ≤ A.det.re := (RCLike.nonneg_iff.mp hA.det_nonneg).1
  rw [Matrix.det_fin_two, ← hA.isHermitian.apply 1 0] at hd
  simp only [Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im,h0,h1,mul_zero,sub_zero] at hd
  have hn : ‖A 0 1‖^2 = (A 0 1).re^2 + (A 0 1).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    ring
  nlinarith only [hd,hn]

/-- Every positive contraction on two coordinates has effective off-diagonal
    modulus at most one half, and the two diagonal Cauchy bounds. -/
theorem psd_contraction_two (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : A.PosSemidef) (hB : (1-A).PosSemidef) :
    ‖A 0 1‖ ≤ 1/2 ∧ ‖A 0 1‖^2 ≤ (A 0 0).re ∧
      ‖A 0 1‖^2 ≤ (A 1 1).re := by
  have ha : 0 ≤ (A 0 0).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 0 0)).1
  have hc : 0 ≤ (A 1 1).re := (RCLike.nonneg_iff.mp (hA.diag_nonneg : 0 ≤ A 1 1)).1
  have ha' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 0 0)).1
  have hc' : 0 ≤ ((1-A : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re :=
    (RCLike.nonneg_iff.mp (hB.diag_nonneg : 0 ≤ (1-A) 1 1)).1
  have ha1 : (A 0 0).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using ha'
  have hc1 : (A 1 1).re ≤ 1 := by simpa [Matrix.sub_apply,Matrix.one_apply] using hc'
  have hcomp := psd_two_offdiag_bound (1-A) hB
  have hcomp' : ‖A 0 1‖^2 ≤ (1-(A 0 0).re)*(1-(A 1 1).re) := by
    simpa [Matrix.sub_apply,Matrix.one_apply] using hcomp
  exact scalar_contraction_bound _ _ _ ha hc (norm_nonneg _) ha1 hc1
    (psd_two_offdiag_bound A hA) hcomp'


end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior

open scoped ComplexOrder Matrix

                                                                          
                                                                
theorem gram_inverse_contraction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (C : Matrix m n ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ((1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef ∧
    (1-(1+x • (Cᴴ * C) : Matrix n n ℂ)⁻¹).PosSemidef := by
  let X : Matrix n n ℂ := x • (Cᴴ*C)
  let G : Matrix n n ℂ := 1+X
  have hX : X.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self C).smul hx
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef hX
  have hGi : G⁻¹.PosSemidef := hG.inv.posSemidef
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  have hGG := Matrix.mul_nonsing_inv G hdet
  have hG'G := Matrix.nonsing_inv_mul G hdet
  have hX2 : (X*X).PosSemidef := by
    simpa only [hX.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self X
  have hQ : (X+X*X).PosSemidef := hX.add hX2
  have hc := hQ.conjTranspose_mul_mul_same G⁻¹
  rw [hGi.isHermitian.eq] at hc
  have hform : X+X*X=G*G-G := by
    unfold G
    noncomm_ring
  have he : G⁻¹*(X+X*X)*G⁻¹=1-G⁻¹ := by
    rw [hform,mul_sub,sub_mul,←mul_assoc G⁻¹ G G,hG'G,one_mul,hGG,one_mul]
  rw [he] at hc
  exact ⟨hGi,hc⟩

end Astra2.BenzenoidOneInterior

end

section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma reindex_inverse {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (e : n ≃ m) (hA : IsUnit A) :
    (A.submatrix e e)⁻¹=A⁻¹.submatrix e e := by
  let B := A.submatrix e e
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hdet' : IsUnit B.det := by
    unfold B
    rw [Matrix.det_submatrix_equiv_self]
    exact hdet
  have he : B*(A⁻¹.submatrix e e)=1 := by
    unfold B
    rw [Matrix.submatrix_mul_equiv,Matrix.mul_nonsing_inv _ hdet,Matrix.submatrix_one_equiv e]
  calc
    B⁻¹=B⁻¹*1 := by simp
    _=B⁻¹*(B*(A⁻¹.submatrix e e)) := by rw [he]
    _=A⁻¹.submatrix e e := Matrix.nonsing_inv_mul_cancel_left _ _ hdet'

def splitColor {ι : Type*} (color : ι → Bool) (s : Bool) :=
  Equiv.sumCompl (fun i=>color i≠s)

noncomputable def bipartiteBlock {ι : Type*} (color : ι → Bool) (s : Bool)
    (A : Matrix ι ι ℂ) :
    Matrix {i // color i≠s} {i // ¬color i≠s} ℂ := fun i j=>A i.val j.val

theorem bipartite_reindex {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).submatrix
      (splitColor color s) (splitColor color s) =
      Matrix.fromBlocks (1 : Matrix {i // color i≠s} {i // color i≠s} ℂ)
        ((Complex.I*(t:ℂ)) • bipartiteBlock color s A)
        ((Complex.I*(t:ℂ)) • (bipartiteBlock color s A)ᴴ)
        (1 : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ) := by
  classical
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · have hc : color i.val=color j.val := by
      have hi := i.property
      have hj := j.property
      cases h₁ : color i.val <;> cases h₂ : color j.val <;> cases s <;> simp_all
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]
  · have hn : i.val≠j.val := by intro e; exact i.property (e.symm ▸ not_not.mp j.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,hn]
  · have hn : i.val≠j.val := by intro e; exact j.property (e ▸ not_not.mp i.property)
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,bipartiteBlock,Matrix.conjTranspose_apply,hn]
    exact Or.inl (hA.apply i.val j.val).symm
  · have hc : color i.val=color j.val :=
      (not_not.mp i.property).trans (not_not.mp j.property).symm
    simp [Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
      splitColor,hz _ _ hc,Subtype.ext_iff]

theorem bipartite_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) :
    0 < (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let C := bipartiteBlock color s A
  have hh : D.det=(1+t^2 • (Cᴴ*C) : Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ).det := by
    rw [←Matrix.det_submatrix_equiv_self (splitColor color s) D]
    change (D.submatrix (splitColor color s) (splitColor color s)).det=_
    rw [show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
    rw [det_sector_schur _ _ _ _ isUnit_one,Matrix.det_one,one_mul,inv_one,Matrix.mul_one,bipartite_schur_eq_gram]
  rw [show (1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ).det=D.det from rfl,hh]
  exact (Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self C).smul (sq_nonneg t))).det_pos

theorem bipartite_same_color_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (s : Bool)
    (hA : A.IsHermitian) (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (u v : {i // ¬color i≠s}) :
    ((1+(Complex.I*(t:ℂ)) • A : Matrix ι ι ℂ)⁻¹) u.val v.val =
    ((1+t^2 • ((bipartiteBlock color s A)ᴴ*bipartiteBlock color s A) :
      Matrix {i // ¬color i≠s} {i // ¬color i≠s} ℂ)⁻¹) u v := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  have hD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr
    (isUnit_iff_ne_zero.mpr (ne_of_gt (bipartite_det_positive A color s hA hz t)))
  have he : D⁻¹ u.val v.val =
      (D.submatrix (splitColor color s) (splitColor color s))⁻¹ (Sum.inr u) (Sum.inr v) := by
    rw [reindex_inverse D _ hD]
    rfl
  change D⁻¹ u.val v.val=_
  rw [he,show D.submatrix (splitColor color s) (splitColor color s)=_ from bipartite_reindex A color s hA hz t]
  exact actual_internal_inverse_block _ _ _ _


end Astra2.BenzenoidOneInterior
end

section

/-! Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive
end

section
namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

end Astra2.BenzenoidFive

end

section

namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-- Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-- Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

/-- Schur sector data: the internal determinant, effective terminal diagonal
    increments, and rotated modulus of the terminal coupling. -/
structure SectorData where
  D : ℝ
  α : ℝ
  β : ℝ
  b : ℝ

def SectorData.Valid (x : ℝ) (s : SectorData) : Prop :=
  0 < s.D ∧ 0 ≤ s.α ∧ 0 ≤ s.β ∧ 0 ≤ s.b ∧
  2*s.b ≤ x ∧ s.b^2 ≤ x*s.α ∧ s.b^2 ≤ x*s.β ∧ s.b^2 ≤ s.α*s.β

def SectorData.InvariantsLE (s t : SectorData) : Prop :=
  s.D ≤ t.D ∧ s.D*s.α ≤ t.D*t.α ∧ s.D*s.β ≤ t.D*t.β ∧
  s.D*(s.α*s.β-s.b^2) ≤ t.D*(t.α*t.β-t.b^2) ∧ s.D*s.b ≤ t.D*t.b

noncomputable def gluedScore (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ) : ℝ :=
  s.D*t.D*u.D *
    coreDet x (1+x+s.α+u.β) (1+x+s.β+t.α) (1+x+t.β+u.α)
      s.b t.b u.b φ ψ χ

theorem gluedScore_align (x : ℝ) (s t u : SectorData) (φ ψ χ : ℝ)
    (hx : 0 ≤ x) (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x) :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s t u 0 0 0 := by
  obtain ⟨hDs,has,hbs,hss,hhalf,_,_,_⟩ := hs
  obtain ⟨hDt,hat,hbt,hst,_,_,htc,_⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,_,huc,_,_⟩ := hu
  have hc : x+2*t.b*u.b ≤ x*((1+x+t.β+u.α)-x) := by
    nlinarith only [htc,huc,sq_nonneg (t.b-u.b)]
  have he := core_align_quantitative x (1+x+s.α+u.β) (1+x+s.β+t.α)
    (1+x+t.β+u.α) s.b t.b u.b φ ψ χ hx hss hst hsu
      (by linarith) (by linarith) (by linarith) hhalf hc
  have ha := rgap_nonneg φ
  have hb := rgap_nonneg ψ
  have hχ := rgap_nonneg χ
  have hnon : 0 ≤ 2*(x*s.b*rgap φ+
    x*t.b*((1+x+s.α+u.β)-x)*rgap ψ+
    x*u.b*((1+x+s.β+t.α)-x)*rgap χ) := by
    have h₁ : 0≤(1+x+s.α+u.β)-x := by linarith
    have h₂ : 0≤(1+x+s.β+t.α)-x := by linarith
    positivity
  have hdet := sub_nonneg.mp (hnon.trans he)
  exact mul_le_mul_of_nonneg_left hdet (by positivity)

noncomputable def outsideDet (x a b c d r s : ℝ) : ℝ :=
  (Matrix.det (!![1+x+a,x,x-r; x,1+x+b,x-s; x-r,x-s,1+x+c+d] :
    Matrix (Fin 3) (Fin 3) ℝ))

/-- The actual outside Schur determinant is strictly positive even with one
    entire sector's terminal correction omitted. This is a polynomial proof,
    using the two remaining sector positive-compression inequalities. -/
lemma outsideDet_pos (x a b c d r s : ℝ)
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hR : r^2≤a*d) (hS : s^2≤b*c) :
    0 < outsideDet x a b c d r s := by
  have hform : outsideDet x a b c d r s =
    (1+a)*(1+b)+(1+a)*c+(1+b)*d+(1+a)*(b*c-s^2)+(1+b)*(a*d-r^2) +
      x*(a*b+a*c+(a*d-r^2)+2*a*s+2*a+(b*c-s^2)+b*d+2*b*r+2*b+
        2*c+2*d+2*r*s+2*r+2*s+3) := by
    simp [outsideDet,Matrix.det_fin_three]
    ring
  rw [hform]
  have hR' := sub_nonneg.mpr hR
  have hS' := sub_nonneg.mpr hS
  positivity

lemma aligned_core_is_det (x d₁ d₂ d₃ b₁ b₂ b₃ : ℝ) :
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 =
      Matrix.det (!![d₁,x-b₁,x-b₃; x-b₁,d₂,x-b₂; x-b₃,x-b₂,d₃] :
        Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [coreDet,Matrix.det_fin_three]
  ring

lemma two_by_two_coefficient (x d e q : ℝ) (hx : 0 ≤ x)
    (hd : x ≤ d) (he : x ≤ e) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ d*e-q^2 := by
  have h₁ : 0 ≤ (d-x)*e := mul_nonneg (sub_nonneg.mpr hd) (hx.trans he)
  have h₂ : 0 ≤ x*(e-x) := mul_nonneg hx (sub_nonneg.mpr he)
  have h₃ : 0 ≤ (x-q)*(x+q) := mul_nonneg (sub_nonneg.mpr hqq) (add_nonneg hx hq)
  nlinarith only [h₁,h₂,h₃]

/-- After effective alignment the five physically meaningful invariant
    comparisons suffice for replacing one actual sector. -/
theorem gluedScore_replace_first (x : ℝ) (s s' t u : SectorData)
    (hx : 0 ≤ x) (ht : t.Valid x) (hu : u.Valid x) (hle : s.InvariantsLE s') :
    gluedScore x s t u 0 0 0 ≤ gluedScore x s' t u 0 0 0 := by
  obtain ⟨hDt,hat,hbt,hst,hht,_,_,hct⟩ := ht
  obtain ⟨hDu,hau,hbu,hsu,hhu,_,_,hcu⟩ := hu
  obtain ⟨hD,hA,hB,hP,hC⟩ := hle
  let da := 1+x+u.β
  let db := 1+x+t.α
  let dc := 1+x+t.β+u.α
  let p := x-u.b
  let q := x-t.b
  let K := outsideDet x u.β t.α t.β u.α u.b t.b
  have hk : 0 ≤ K := (outsideDet_pos x u.β t.α t.β u.α u.b t.b hx hbu hat hbt hau hsu hst
    (by simpa [mul_comm] using hcu) hct).le
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p ≤ x := by dsimp [p]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q ≤ x := by dsimp [q]; linarith
  have hda : x ≤ da := by dsimp [da]; linarith
  have hdb : x ≤ db := by dsimp [db]; linarith
  have hdc : x ≤ dc := by dsimp [dc]; linarith
  let A := db*dc-q^2
  let B := da*dc-p^2
  let C := 2*(x*dc-p*q)
  have hA0 : 0 ≤ A := two_by_two_coefficient _ _ _ _ hx hdb hdc hq0 hq1
  have hB0 : 0 ≤ B := two_by_two_coefficient _ _ _ _ hx hda hdc hp0 hp1
  have hC0 : 0 ≤ C := mul_nonneg (by norm_num)
    (core_glue_nonnegative_coefficient _ _ _ _ hx hdc hp0 hp1 hq0 hq1)
  have hc0 : 0 ≤ dc := hx.trans hdc
  have he (v : SectorData) : gluedScore x v t u 0 0 0 =
      (t.D*u.D)*(K*v.D+A*(v.D*v.α)+B*(v.D*v.β)+
        dc*(v.D*(v.α*v.β-v.b^2))+C*(v.D*v.b)) := by
    unfold gluedScore
    rw [aligned_core_is_det]
    have hdet := core_glue_det x da db dc p q v.α v.β v.b
    unfold da db dc p q at hdet
    rw [show 1+x+v.α+u.β=1+x+u.β+v.α by ring]
    rw [show 1+x+v.β+t.α=1+x+t.α+v.β by ring]
    rw [hdet]
    unfold K A B C da db dc p q outsideDet
    ring
  rw [he,he]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hDt.le hDu.le)
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hD hk) (mul_le_mul_of_nonneg_left hA hA0))
    (mul_le_mul_of_nonneg_left hB hB0)) (mul_le_mul_of_nonneg_left hP hc0))
    (mul_le_mul_of_nonneg_left hC hC0)

lemma gluedScore_rotate (x : ℝ) (s t u : SectorData) :
    gluedScore x s t u 0 0 0=gluedScore x t u s 0 0 0 := by
  simp [gluedScore,coreDet]
  ring

theorem three_sector_invariant_comparison (x : ℝ) (s s' t t' u u' : SectorData)
    (φ ψ χ : ℝ) (hx : 0 ≤ x)
    (hs : s.Valid x) (ht : t.Valid x) (hu : u.Valid x)
    (hs' : s'.Valid x) (ht' : t'.Valid x) (hu' : u'.Valid x)
    (hss : s.InvariantsLE s') (htt : t.InvariantsLE t') (huu : u.InvariantsLE u') :
    gluedScore x s t u φ ψ χ ≤ gluedScore x s' t' u' 0 0 0 := by
  calc
    _ ≤ gluedScore x s t u 0 0 0 := gluedScore_align x s t u φ ψ χ hx hs ht hu
    _ ≤ gluedScore x s' t u 0 0 0 := gluedScore_replace_first x s s' t u hx ht hu hss
    _ = gluedScore x t u s' 0 0 0 := gluedScore_rotate x s' t u
    _ ≤ gluedScore x t' u s' 0 0 0 := gluedScore_replace_first x t t' u s' hx hu hs' htt
    _ = gluedScore x u s' t' 0 0 0 := gluedScore_rotate x t' u s'
    _ ≤ gluedScore x u' s' t' 0 0 0 := gluedScore_replace_first x u u' s' t' hx hs' ht' huu
    _ = _ := gluedScore_rotate x u' s' t'


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

noncomputable def terminalCouplingB {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix ι (Fin 2) ℂ :=
  fun i j=>if i=e j then Complex.I*(t:ℂ)*z j else 0

noncomputable def terminalCouplingC {ι : Type*} [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (t : ℝ) : Matrix (Fin 2) ι ℂ :=
  fun i j=>if j=e i then Complex.I*(t:ℂ)*star (z i) else 0

noncomputable def effectiveSector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(terminalCouplingC e z t*D⁻¹*terminalCouplingB e z t)

lemma terminalCoupling_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (P : Matrix ι ι ℂ) (t : ℝ)
    (i j : Fin 2) :
    (terminalCouplingC e z t*P*terminalCouplingB e z t) i j =
      -((t^2:ℝ):ℂ)*star (z i)*P (e i) (e j)*z j := by
  classical
  have he (k : ι) : (terminalCouplingC e z t*P) i k =
      Complex.I*(t:ℂ)*star (z i)*P (e i) k := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (e i)]
    · simp [terminalCouplingC]
    · intro a _ hne; simp [terminalCouplingC,hne]
    · simp
  rw [Matrix.mul_apply,Finset.sum_eq_single (e j)]
  · rw [he]
    simp only [terminalCouplingB,if_pos rfl]
    push_cast
    calc
      _=Complex.I^2*(t:ℂ)^2*star (z i)*P (e i) (e j)*z j := by ring
      _=_ := by rw [Complex.I_sq]; ring
  · intro a _ hne; simp [terminalCouplingB,hne]
  · simp

lemma effectiveSector_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (D : Matrix ι ι ℂ) (t : ℝ) (i j : Fin 2) :
    effectiveSector e z D t i j =
      ((t^2:ℝ):ℂ)*star (z i)*D⁻¹ (e i) (e j)*z j := by
  rw [effectiveSector,Matrix.neg_apply,terminalCoupling_product]
  ring

noncomputable def gramSector (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := fun i j=>(x:ℂ)*star (z i)*P i j*z j

lemma gramSector_posSemidef (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ)
    (x : ℝ) (hx : 0 ≤ x) (hP : P.PosSemidef) :
    (gramSector P z x).PosSemidef := by
  let U := Matrix.diagonal z
  have h := (hP.conjTranspose_mul_mul_same U).smul hx
  convert h using 1
  ext i j
  simp [gramSector,U,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply]
  ring

lemma gramSector_diag (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hz : ∀ i,‖z i‖=1) (i : Fin 2) : gramSector P z x i i=(x:ℂ)*P i i := by
  have h : star (z i)*z i=1 := by
    apply Complex.ext
    · simp [Complex.star_def,Complex.mul_re,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hz]
    · simp [Complex.star_def,Complex.mul_im]; ring
  unfold gramSector
  calc
    _=(x:ℂ)*P i i*(star (z i)*z i) := by ring
    _=_ := by rw [h,mul_one]

lemma gramSector_norm (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x : ℝ)
    (hx : 0 ≤ x) (hz : ∀ i,‖z i‖=1) (i j : Fin 2) :
    ‖gramSector P z x i j‖=x*‖P i j‖ := by
  simp [gramSector,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hz]

noncomputable def dataOf (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) : SectorData :=
  ⟨d,(S 0 0).re,(S 1 1).re,‖S 0 1‖⟩

theorem gramSector_dataValid (P : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) (x d : ℝ)
    (hx : 0 ≤ x) (hd : 0 < d) (hz : ∀ i,‖z i‖=1)
    (hP : P.PosSemidef) (hQ : (1-P).PosSemidef) :
    (dataOf d (gramSector P z x)).Valid x := by
  have h := psd_contraction_two P hP hQ
  have hS := gramSector_posSemidef P z x hx hP
  have hS0 : 0 ≤ (gramSector P z x 0 0).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 0 0)).1
  have hS1 : 0 ≤ (gramSector P z x 1 1).re :=
    (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ gramSector P z x 1 1)).1
  change 0<d ∧ _
  refine ⟨hd,hS0,hS1,norm_nonneg _,?_,?_,?_,psd_two_offdiag_bound _ hS⟩
  · change 2*‖gramSector P z x 0 1‖≤x
    rw [gramSector_norm P z x hx hz]
    have hn := mul_le_mul_of_nonneg_left h.1 hx
    linarith
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 0 0).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.1 (sq_nonneg x)]
  · change ‖gramSector P z x 0 1‖^2≤x*(gramSector P z x 1 1).re
    rw [gramSector_norm P z x hx hz,gramSector_diag P z x hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg x)]


end Astra2.BenzenoidOneInterior
end



section

namespace Astra2.BenzenoidOneInterior

open Matrix Finset
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {S : ι → Type*} [∀ i,Fintype (S i)] [∀ i,DecidableEq (S i)]

def sigmaFiberEquiv (i : ι) : {v : Σ j,S j // v.1=i} ≃ S i where
  toFun v := cast (congrArg S v.property) v.val.2
  invFun v := ⟨⟨i,v⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨j,v⟩,h⟩
    change j=i at h
    subst j
    rfl
  right_inv := fun _=>rfl

theorem det_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ) :
    (Matrix.blockDiagonal' D).det = ∏ i,(D i).det := by
  classical
  have ht : (Matrix.blockDiagonal' D).BlockTriangular (fun v => v.1) := by
    intro u v h
    rcases u with ⟨i,u⟩
    rcases v with ⟨j,v⟩
    exact Matrix.blockDiagonal'_apply_ne D u v (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Matrix.det_reindex_self (sigmaFiberEquiv (S:=S) i)]
  congr 1
  ext u v
  change Matrix.blockDiagonal' D ⟨i,u⟩ ⟨i,v⟩=D i u v
  exact Matrix.blockDiagonal'_apply_eq D i u v

lemma block_diagonal_isUnit (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) : IsUnit (Matrix.blockDiagonal' D) := by
  classical
  rw [Matrix.isUnit_iff_isUnit_det,det_dependent_block_diagonal]
  exact IsUnit.prod_univ_iff.mpr fun i => (Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i)

theorem inverse_dependent_block_diagonal (D : ∀ i, Matrix (S i) (S i) ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    (Matrix.blockDiagonal' D)⁻¹=Matrix.blockDiagonal' (fun i=>(D i)⁻¹) := by
  classical
  let M := Matrix.blockDiagonal' D
  let N := Matrix.blockDiagonal' (fun i=>(D i)⁻¹)
  have he : M*N=1 := by
    rw [show M*N=Matrix.blockDiagonal' (fun i=>D i*(D i)⁻¹) from
      (Matrix.blockDiagonal'_mul _ _).symm]
    have h : (fun i=>D i*(D i)⁻¹)=(1 : ∀ i,Matrix (S i) (S i) ℂ) := by
      funext i
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det (D i)).mp (hD i))
    rw [h,Matrix.blockDiagonal'_one]
  have hM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp (block_diagonal_isUnit D hD)
  calc
    M⁻¹=M⁻¹*1 := by simp
    _=M⁻¹*(M*N) := by rw [he]
    _=N := Matrix.nonsing_inv_mul_cancel_left _ _ hM

variable {γ : Type*} [Fintype γ]

def rowBlock (B : Matrix (Σ i,S i) γ ℂ) (i : ι) : Matrix (S i) γ ℂ :=
  fun u k=>B ⟨i,u⟩ k

def colBlock (C : Matrix γ (Σ i,S i) ℂ) (i : ι) : Matrix γ (S i) ℂ :=
  fun j u=>C j ⟨i,u⟩

lemma col_mul_dependent_diagonal (C : Matrix γ (Σ i,S i) ℂ)
    (D : ∀ i,Matrix (S i) (S i) ℂ) (j : γ) (i : ι) (v : S i) :
    (C*Matrix.blockDiagonal' D) j ⟨i,v⟩=(colBlock C i*D i) j v := by
  classical
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · intro j' _ hne
    apply Finset.sum_eq_zero
    intro u _
    rw [Matrix.blockDiagonal'_apply_ne D u v hne,mul_zero]
  · simp

theorem schur_dependent_block_sum (D : ∀ i,Matrix (S i) (S i) ℂ)
    (C : Matrix γ (Σ i,S i) ℂ) (B : Matrix (Σ i,S i) γ ℂ)
    (hD : ∀ i,IsUnit (D i)) :
    C*(Matrix.blockDiagonal' D)⁻¹*B=
      ∑ i, colBlock C i*(D i)⁻¹*rowBlock B i := by
  classical
  rw [inverse_dependent_block_diagonal D hD]
  ext j k
  simp only [Matrix.mul_apply,Matrix.sum_apply,← Finset.univ_sigma_univ,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro v _
  have hh := col_mul_dependent_diagonal C (fun i=>(D i)⁻¹) j i v
  simp only [Matrix.mul_apply,← Finset.univ_sigma_univ,Finset.sum_sigma] at hh
  rw [hh]
  rfl


end Astra2.BenzenoidOneInterior
end





section
namespace Astra2.BenzenoidOneInterior

open Matrix
open scoped Matrix ComplexOrder

lemma complex_norm_eq_re_of_nonneg (z : ℂ) (hz : 0 ≤ z) : ‖z‖=z.re := by
  have h := congrArg Complex.re (Complex.norm_of_nonneg' hz)
  simpa using h

lemma real_of_complex_nonneg (z : ℂ) (hz : 0 ≤ z) : z=(z.re:ℂ) := by
  apply Complex.ext
  · simp
  · exact (RCLike.nonneg_iff.mp hz).2.trans (by simp)

lemma psd_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    S.det.re=(S 0 0).re*(S 1 1).re-‖S 0 1‖^2 := by
  have h0 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 0 0)).2
  have h1 := (RCLike.nonneg_iff.mp (hS.diag_nonneg : 0 ≤ S 1 1)).2
  change (S 0 0).im=0 at h0
  change (S 1 1).im=0 at h1
  rw [Matrix.det_fin_two,←hS.isHermitian.apply 1 0]
  simp only [Complex.sub_re,Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    h0,h1,mul_zero,sub_zero]
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

                                                                        
                                                                         
                                                                           
end Astra2.BenzenoidOneInterior

end





section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
open Real Filter Set MeasureTheory Topology Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxCoulson
noncomputable def primitive (a t : ℝ) : ℝ :=
  t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a)

lemma primitive_zero : primitive 0 = fun _ => 0 := by
  funext t
  simp [primitive]

lemma deriv_primitive (a t : ℝ) (ht : 0 < t) (ha : 0 ≤ a) :
    HasDerivAt (primitive a) (Real.log (1 + (a/t)^2)) t := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simpa using (hasDerivAt_const t (0 : ℝ))
  have ha0 : a ≠ 0 := h
  have ht0 : t ≠ 0 := ne_of_gt ht
  have hpos : 0 < 1+(a/t)^2 := by positivity
  have hdiv := (hasDerivAt_const t a).div (hasDerivAt_id t) ht0
  have hlog := ((hasDerivAt_const t (1:ℝ)).add (hdiv.pow 2)).log (ne_of_gt hpos)
  have har := (Real.hasDerivAt_arctan (t/a)).comp t ((hasDerivAt_id t).div_const a)
  have hf := ((hasDerivAt_id t).mul hlog).add (har.const_mul (2*a))
  convert hf using 1 <;> try rfl
  all_goals first | (funext x; rfl) | (change Real.log (1+(a/t)^2) = Real.log (1+(a/t)^2); rfl) | skip
  all_goals
    change Real.log (1+(a/t)^2) =
      1*Real.log (1+(a/t)^2) + t*((0+2*(a/t)^(2-1)*((0*t-a*1)/t^2))/(1+(a/t)^2))+
        2*a*(1/(1+(t/a)^2)*(1/a))
    norm_num
    field_simp [ha0, ht0, ne_of_gt hpos,
      show 1+(t/a)^2 ≠ 0 by positivity]
    <;> ring

lemma tendsto_primitive_top (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) atTop (𝓝 (Real.pi*a)) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have hp : 0 < a := lt_of_le_of_ne ha (Ne.symm h)
  have h1 : Tendsto (fun t : ℝ => t * (a/t)^2) atTop (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => a^2*t⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (a^2)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    field_simp [ne_of_gt hx] <;> ring
  have hlog := Real.tendsto_mul_log_one_add_of_tendsto h1
  have hdiv : Tendsto (fun t : ℝ => t/a) atTop atTop :=
    tendsto_id.atTop_div_const hp
  have har := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp hdiv
  have hh := hlog.add (har.const_mul (2*a))
  change Tendsto (fun t => t * Real.log (1 + (a/t)^2) + 2*a*Real.arctan (t/a))
      atTop (𝓝 (π*a))
  simpa only [Function.comp_apply, show (0:ℝ)+2*a*(π/2)=π*a by ring] using hh

lemma tendsto_primitive_zero (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (primitive a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h : a = 0
  · subst a
    rw [primitive_zero]
    simp
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hpoly : Tendsto (fun t : ℝ => t^2+a^2) (𝓝[>] 0) (𝓝 (0^2+a^2)) :=
    (ht.pow 2).add tendsto_const_nhds
  have hlog := hpoly.log (by simpa using pow_ne_zero 2 h)
  have hfirst := ht.mul hlog
  have hsecond : Tendsto (fun t : ℝ => 2 * t * Real.log t) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ)<1 by norm_num)
    simpa [Real.rpow_one, mul_comm, mul_left_comm, mul_assoc] using hh.const_mul 2
  have hthird := ((Real.continuous_arctan.tendsto (0/a)).comp (ht.div_const a)).const_mul (2*a)
  have hf := (hfirst.sub hsecond).add hthird
  have hf0 : Tendsto (fun t : ℝ => t * Real.log (t^2+a^2)-2*t*Real.log t+2*a*Real.arctan (t/a))
      (𝓝[>] 0) (𝓝 0) := by simpa [Function.comp_def] using hf
  refine hf0.congr' ?_
  filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0)] with t ht0
  have ht1 : 0 < t := ht0
  have hn : t ≠ 0 := ne_of_gt ht1
  unfold primitive
  rw [show 1+(a/t)^2=(t^2+a^2)/(t^2) by field_simp [hn] <;> ring,
      Real.log_div (by positivity) (pow_ne_zero 2 hn), Real.log_pow]
  ring

theorem spectral_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hprod : ∀ t : ℝ, 0 < t →
      (∏ i, (1+(a i/t)^2)) ≤ ∏ i, (1+(b i/t)^2)) :
    (∑ i, a i) ≤ ∑ i, b i := by
  classical
  let G (t : ℝ) := (∑ i, primitive (b i) t) - ∑ i, primitive (a i) t
  let D (t : ℝ) := (∑ i, Real.log (1+(b i/t)^2)) - ∑ i, Real.log (1+(a i/t)^2)
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt G (D t) t := by
    exact (HasDerivAt.fun_sum fun i _ => deriv_primitive (b i) t ht (hb i)).sub
      (HasDerivAt.fun_sum fun i _ => deriv_primitive (a i) t ht (ha i))
  have hd (t : ℝ) (ht : 0 < t) : 0 ≤ D t := by
    have H := Real.log_le_log (show 0 < ∏ i, (1+(a i/t)^2) by positivity) (hprod t ht)
    rw [Real.log_prod (fun i _ => by positivity), Real.log_prod (fun i _ => by positivity)] at H
    exact sub_nonneg.mpr H
  have hm : MonotoneOn G (Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun t ht => (hg t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro t ht
      rw [(hg t ht).deriv]
      exact hd t ht
  have hzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_zero (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_zero (a i) (ha i))
    simpa [G] using h1.sub h2
  have htop : Tendsto G atTop (𝓝 (π*((∑ i, b i)-∑ i, a i))) := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset κ)
      (fun i _ => tendsto_primitive_top (b i) (hb i))
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι)
      (fun i _ => tendsto_primitive_top (a i) (ha i))
    simpa [G, Finset.mul_sum, mul_sub] using h1.sub h2
  have hn (t : ℝ) (ht : 0 < t) : 0 ≤ G t := by
    apply le_of_tendsto hzero
    filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Ioi 0),
      (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with x hx hxt
    exact hm hx ht (le_of_lt hxt)
  have H := ge_of_tendsto htop ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hn x hx)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left Real.pi_pos).mp H)

end FluxCoulson
end Astra2.BenzenoidOneInterior.Geometry
end

section
open Matrix Polynomial Complex Finset
open scoped BigOperators

/- Exact public merged catacondensed source da5a685f; Coulson spectral comparison adapted with original credits, no change to mathematical statement. -/
namespace Astra2.BenzenoidOneInterior.Geometry
namespace FluxSpectrum
noncomputable def scaled {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ) :
    Matrix ι ι ℂ := 1 + (Complex.I / (t:ℂ)) • A

lemma scaled_charmatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (t : ℝ)
    (ht : 0 < t) :
    scaled A t = (-Complex.I/(t:ℂ)) • (Matrix.scalar ι (Complex.I*(t:ℂ)) - A) := by
  ext i j
  have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht)
  by_cases h : i=j
  · subst j
    simp [scaled, Matrix.one_apply, Matrix.scalar_apply]
    field_simp [ht0]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp [scaled, Matrix.one_apply, Matrix.scalar_apply, h]
    ring

lemma root_mass {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    (A.charpoly.roots.map (fun z => ‖z‖)).sum = ∑ i, |hA.eigenvalues i| := by
  rw [hA.roots_charpoly_eq_eigenvalues]
  simp [Multiset.map_map, Function.comp_def, Complex.norm_real]

lemma determinant_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (t : ℝ) (ht : 0 < t) :
    ‖(scaled A t).det‖^2 = ∏ i, (1+(|hA.eigenvalues i|/t)^2) := by
  have Hnorm : ‖(scaled A t).det‖ =
      (1/t)^Fintype.card ι * ∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖ := by
    rw [scaled_charmatrix A t ht, Matrix.det_smul, ← Matrix.eval_charpoly,
      hA.charpoly_eq, Polynomial.eval_prod, norm_mul, norm_pow]
    simp [norm_prod,Real.norm_eq_abs,abs_of_pos ht]
  have h (x : ℝ) : ‖Complex.I*(t:ℂ)-(x:ℂ)‖^2 = t^2+x^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp <;> ring
  have Hprod : (∏ i, ‖Complex.I*(t:ℂ)-(hA.eigenvalues i:ℂ)‖)^2 =
      ∏ i, (t^2+(hA.eigenvalues i)^2) := by
    rw [←Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i hi
    exact h _
  rw [Hnorm,mul_pow,Hprod,←pow_mul]
  rw [show (1/t)^(Fintype.card ι*2)=(∏ _ : ι, (1/t)^2) by
        rw [Finset.prod_const, Finset.card_univ, ← pow_mul, Nat.mul_comm],
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  simp only [div_pow, one_pow, sq_abs]
  field_simp [ne_of_gt ht] <;> ring

end FluxSpectrum
end Astra2.BenzenoidOneInterior.Geometry
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix BigOperators
open Matrix

lemma hamiltonian_eq_physicalAdj (H : Finset Cell) (θ : Vertex → Vertex → ℝ) :
    hamiltonian H θ=physicalAdj H θ (Subtype.val : verts H→Vertex) := by
  classical
  ext u v
  simp [hamiltonian,physicalAdj,phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- Root membership, cover and cross-interface constraints are sufficient
for the physical Schur assembly. A designated sector may itself have a
complete interior triangle, so an ordinary singleton-graft assumption
is neither imposed nor asserted. -/
structure SectorPartition (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  root_mem : ∀ i,core i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,cellGraph.Adj u v→u=core i∧v=core j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
/- Adapted actual geometry: BenzenoidOneInteriorSectorVerticesV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Two distinct original cells meeting one physical vertex are adjacent.
    This elementary lemma is adapted from da5a685f, retaining the lattice. -/
lemma sector_cells_adj {v : Vertex} {c d : Cell} (hc : c∈cellsOf v)
    (hd : d∈cellsOf v) (hne : c≠d) : cellGraph.Adj c d := by
  rcases v with ⟨a,b,t⟩
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  cases t <;> simp only [cellsOf,Finset.mem_insert,Finset.mem_singleton] at hc hd <;>
    rcases hc with e|e|e <;> rcases hd with f|f|f <;> rw [e,f] at hne ⊢ <;>
    simp [grid_neighbors,Prod.mk.injEq] at hne ⊢ <;> omega

lemma sector_core_mem {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i : Fin 3) : core i∈p.part i :=
  p.root_mem i

theorem sector_vertex_shared_cell {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1

theorem sector_vertices_inter {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := sector_vertex_shared_cell p i j hne u hj c hc hcu
    have e2 := sector_vertex_shared_cell p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,sector_core_mem p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,sector_core_mem p j,hj⟩⟩

/-- A terminal shared with another sector has exactly its own core cell's
    physical incident edges inside this sector. -/
theorem sector_shared_vertex_edge_iff {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (i j : Fin 3) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := sector_vertex_shared_cell p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,sector_core_mem p i⟩⟩

theorem sector_edge_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩

theorem sector_vertex_cover {core : Fin 3 → Cell} {H : Finset Cell}
    (p : SectorPartition core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorIncidenceV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma exists_third_sector (i j : Fin 3) (hne : i≠j) :
    ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

lemma actual_center_in_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (a,b,s)∈verts (p.part i) := by
  exact (vert_iff _ _).mpr ⟨_,sector_core_mem p i,
    (corner_iff _ _).mp (core_center_mem a b s i)⟩

lemma actual_terminal_in_sector_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) :
    terminal a b s k∈verts (p.part i) ↔ i≠k := by
  have yes (j : Fin 3) (hjk : j≠k) : terminal a b s k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,sector_core_mem p j,
      (corner_iff _ _).mp ((core_terminal_mem_iff a b s j k).mpr hjk)⟩
  refine ⟨?_,yes i⟩
  intro hi h
  obtain ⟨j,hji⟩ := exists_ne i
  have hj := yes j (by simpa only [←h] using hji)
  have hc : terminal a b s k∈verts (p.part i)∩verts (p.part j) :=
    Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hji.symm] at hc
  exact (core_terminal_mem_iff a b s i k).mp (Finset.mem_inter.mp hc).1 h

theorem actual_sector_center_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    IsEdge (p.part i) (a,b,s) v ↔ ∃ k : Fin 3, i≠k ∧ v=terminal a b s k := by
  obtain ⟨j,hji⟩ := exists_ne i
  rw [sector_shared_vertex_edge_iff p i j hji.symm _ _ (actual_center_in_sector p j)]
  exact core_center_neighbors a b s i v

theorem actual_sector_terminal_neigh {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) (v : Vertex) :
    IsEdge (p.part i) (terminal a b s k) v ↔
      v=(a,b,s) ∨ v=terminalNext a b s i k := by
  obtain ⟨j,hij,hkj⟩ := exists_third_sector i k hik
  rw [sector_shared_vertex_edge_iff p i j hij _ _
    ((actual_terminal_in_sector_iff p j k).mpr hkj.symm)]
  exact core_terminal_neighbors a b s i k hik v

theorem actual_center_neighbors {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (v : Vertex) :
    IsEdge H (a,b,s) v ↔ ∃ k : Fin 3, v=terminal a b s k := by
  rw [sector_edge_cover p]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨k,_,hk⟩ := (actual_sector_center_neigh p i v).mp hi
    exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    obtain ⟨j,hjk⟩ := exists_ne k
    exact ⟨j,(actual_sector_center_neigh p j v).mpr ⟨k,hjk,hk⟩⟩

theorem actual_sector_terminal_next_mem {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    terminalNext a b s i k∈verts (p.part i) := by
  obtain ⟨_,_,⟨c,hc,hci⟩⟩ := (actual_sector_terminal_neigh p i k hik _).mpr (Or.inr rfl)
  exact (vert_iff _ _).mpr ⟨c,hci,(Finset.mem_inter.mp hc).2⟩

/-- After removal of the shared center and all three terminals, there is no
    cross-sector vertex overlap. -/
theorem sector_interior_unique {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (i j : Fin 3) (hi : u∈verts (p.part i)) (hj : u∈verts (p.part j)) : i=j := by
  by_contra hne
  obtain ⟨k,hik,hjk⟩ := exists_third_sector i j hne
  have hc : u∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [sector_vertices_inter p i j hne,core_corners_inter a b s i j k hne hik hjk] at hc
  rcases Finset.mem_insert.mp hc with he|he
  · exact hu he
  · exact ht k (Finset.mem_singleton.mp he)

theorem no_cross_sector_internal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H)
    (u v : Vertex) (hu : u≠(a,b,s)) (ht : ∀ k, u≠terminal a b s k)
    (hv : v≠(a,b,s)) (hs : ∀ k, v≠terminal a b s k)
    (i j : Fin 3) (hne : i≠j) (hi : u∈verts (p.part i)) (hj : v∈verts (p.part j)) :
    ¬ IsEdge H u v := by
  intro he
  obtain ⟨k,_,_,⟨c,hc,hck⟩⟩ := (sector_edge_cover p u v).mp he
  have huk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).1⟩
  have hvk := (vert_iff _ _).mpr ⟨c,hck,(Finset.mem_inter.mp hc).2⟩
  exact hne ((sector_interior_unique p u hu ht i k hi huk).trans
    (sector_interior_unique p v hv hs k j hvk hj))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorSectorParityV1 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset Equiv

def sectorWithoutCenter {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (verts (p.part i)).erase (a,b,s)

def terminalInSector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i k : Fin 3) (hik : i≠k) :
    sectorWithoutCenter p i :=
  ⟨terminal a b s k,Finset.mem_erase.mpr ⟨terminal_ne_center a b s k,
    (actual_terminal_in_sector_iff p i k).mpr hik⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorVertexEquivV3 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

noncomputable def sectorInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) : Finset Vertex :=
  (sectorWithoutCenter p i).filter (fun v => ∀ k : Fin 3, v≠terminal a b s k)

lemma sectorInterior_mem_iff {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (v : Vertex) :
    v∈sectorInterior p i ↔ v∈verts (p.part i) ∧ v≠(a,b,s) ∧ ∀ k, v≠terminal a b s k := by
  classical
  simp only [sectorInterior,sectorWithoutCenter,Finset.mem_filter,Finset.mem_erase]
  tauto

def sectorEnds (i : Fin 3) : Fin 2 → Fin 3 := ![i+1,i+2]

lemma sectorEnds_ne (i : Fin 3) (k : Fin 2) : i≠sectorEnds i k := by
  fin_cases i <;> fin_cases k <;> decide

lemma sectorEnds_injective (i : Fin 3) : Function.Injective (sectorEnds i) := by
  fin_cases i <;> decide

lemma sectorEnds_cover (i k : Fin 3) (h : i≠k) : ∃ j : Fin 2, sectorEnds i j=k := by
  fin_cases i <;> fin_cases k <;> simp_all <;> decide

noncomputable def nextInInterior {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2) :
    sectorInterior p i :=
  ⟨terminalNext a b s i (sectorEnds i j),(sectorInterior_mem_iff p i _).mpr
    ⟨actual_sector_terminal_next_mem p i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_center a b s i (sectorEnds i j) (sectorEnds_ne i j),
     terminalNext_ne_terminal a b s i (sectorEnds i j)⟩⟩

lemma nextInInterior_injective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Injective (nextInInterior p i) := by
  intro j k h
  by_contra hne
  exact terminalNext_inj_offdiag a b s i (sectorEnds i j) (sectorEnds i k)
    (sectorEnds_ne i j) (sectorEnds_ne i k) (fun h => hne (sectorEnds_injective i h))
    (congrArg Subtype.val h)

noncomputable def localSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) → sectorWithoutCenter p i
  | Sum.inl v => ⟨v.val,Finset.mem_filter.mp v.property |>.1⟩
  | Sum.inr j => terminalInSector p i (sectorEnds i j) (sectorEnds_ne i j)

theorem localSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    Function.Bijective (localSectorVertex p i) := by
  classical
  constructor
  · intro j k h
    rcases j with j|j <;> rcases k with k|k
    · have h' : j.val=k.val := congrArg (fun w : sectorWithoutCenter p i => w.val) h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact False.elim ((sectorInterior_mem_iff p i j.val).mp j.property |>.2.2 _ (congrArg Subtype.val h))
    · exact False.elim ((sectorInterior_mem_iff p i k.val).mp k.property |>.2.2 _ (congrArg Subtype.val h.symm))
    · congr 1
      exact sectorEnds_injective i (terminal_injective a b s (congrArg Subtype.val h))
  · intro v
    by_cases h : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h
      have hk' : i≠k := (actual_terminal_in_sector_iff p i k).mp
        (hk ▸ (Finset.mem_erase.mp v.property).2)
      obtain ⟨j,hj⟩ := sectorEnds_cover i k hk'
      refine ⟨Sum.inr j,Subtype.ext ?_⟩
      change terminal a b s (sectorEnds i j)=v.val
      rw [hj,hk]
    · have h' : v.val∈sectorInterior p i := Finset.mem_filter.mpr ⟨v.property,fun k e=>h ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨v.val,h'⟩,Subtype.ext rfl⟩

noncomputable def localSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) :
    (sectorInterior p i ⊕ Fin 2) ≃ sectorWithoutCenter p i :=
  Equiv.ofBijective _ (localSectorVertex_bijective p i)

abbrev ThreeSectorIndex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :=
  (Σ i : Fin 3, sectorInterior p i) ⊕ (Fin 3 ⊕ Unit)

noncomputable def globalSectorVertex {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    ThreeSectorIndex p → verts H
  | Sum.inl ⟨i,v⟩ => ⟨v.val,(sector_vertex_cover p _).mpr
      ⟨i,((sectorInterior_mem_iff p i v.val).mp v.property).1⟩⟩
  | Sum.inr (Sum.inl k) => ⟨terminal a b s k,by
      obtain ⟨i,hik⟩ := exists_ne k
      exact (sector_vertex_cover p _).mpr ⟨i,(actual_terminal_in_sector_iff p i k).mpr hik⟩⟩
  | Sum.inr (Sum.inr _) => ⟨(a,b,s),(sector_vertex_cover p _).mpr ⟨0,actual_center_in_sector p 0⟩⟩

theorem globalSectorVertex_bijective {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) :
    Function.Bijective (globalSectorVertex p) := by
  classical
  have int_m (i : Fin 3) (v : sectorInterior p i) := (sectorInterior_mem_iff p i v.val).mp v.property
  constructor
  · intro x y he
    have e := congrArg Subtype.val he
    rcases x with ⟨i,u⟩|x <;> rcases y with ⟨j,v⟩|y
    · change u.val=v.val at e
      have hj := (int_m j v).1
      rw [←e] at hj
      have hij := sector_interior_unique p u.val (int_m i u).2.1 (int_m i u).2.2 i j (int_m i u).1 hj
      subst j
      have e' : u=v := Subtype.ext e
      subst v
      rfl
    · rcases y with k|_
      · exact False.elim ((int_m i u).2.2 k e)
      · exact False.elim ((int_m i u).2.1 e)
    · rcases x with k|_
      · exact False.elim ((int_m j v).2.2 k e.symm)
      · exact False.elim ((int_m j v).2.1 e.symm)
    · rcases x with k|x <;> rcases y with l|y
      · change terminal a b s k=terminal a b s l at e
        have hkl := terminal_injective a b s e
        subst l; rfl
      · exact False.elim (terminal_ne_center a b s k e)
      · exact False.elim (terminal_ne_center a b s l e.symm)
      · cases x; cases y; rfl
  · intro v
    by_cases h : v.val=(a,b,s)
    · exact ⟨Sum.inr (Sum.inr ()),Subtype.ext h.symm⟩
    by_cases h' : ∃ k : Fin 3, v.val=terminal a b s k
    · obtain ⟨k,hk⟩ := h'
      exact ⟨Sum.inr (Sum.inl k),Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (sector_vertex_cover p v.val).mp v.property
      have hm := (sectorInterior_mem_iff p i v.val).mpr ⟨hi,h,fun k e=>h' ⟨k,e⟩⟩
      exact ⟨Sum.inl ⟨i,⟨v.val,hm⟩⟩,Subtype.ext rfl⟩

noncomputable def globalSectorEquiv {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) : ThreeSectorIndex p ≃ verts H :=
  Equiv.ofBijective _ (globalSectorVertex_bijective p)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

/- Adapted actual geometry: BenzenoidOneInteriorPhysicalIncidenceV2 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma edge_left_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : u∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).1⟩

lemma edge_right_vertex {H : Finset Cell} {u v : Vertex} (h : IsEdge H u v) : v∈verts H := by
  obtain ⟨_,_,⟨c,hc,hH⟩⟩ := h
  exact (vert_iff _ _).mpr ⟨c,hH,(Finset.mem_inter.mp hc).2⟩

theorem internal_edge_iff_sector {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
    obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
    have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (sector_edge_cover p _ _).mpr ⟨i,h⟩

theorem sector_internal_terminal_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3) (j : Fin 2)
    (u : sectorInterior p i) :
    IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔ u=nextInInterior p i j := by
  have hs : IsEdge H (terminal a b s (sectorEnds i j)) u.val ↔
      IsEdge (p.part i) (terminal a b s (sectorEnds i j)) u.val := by
    constructor
    · intro h
      obtain ⟨k,hk⟩ := (sector_edge_cover p _ _).mp h
      obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
      have e := sector_interior_unique p u.val hcenter hterm i k hi (edge_right_vertex hk)
      exact e ▸ hk
    · intro h
      exact (sector_edge_cover p _ _).mpr ⟨i,h⟩
  rw [hs,actual_sector_terminal_neigh p i (sectorEnds i j) (sectorEnds_ne i j)]
  have hn := ((sectorInterior_mem_iff p i u.val).mp u.property).2.1
  simp only [hn,false_or]
  refine ⟨?_,?_⟩
  · intro h
    apply Subtype.ext
    exact h
  · intro h
    exact congrArg (fun w : sectorInterior p i=>w.val) h

theorem sector_internal_missing_terminal_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (terminal a b s i) u.val := by
  intro h
  obtain ⟨j,hj⟩ := (sector_edge_cover p _ _).mp h
  obtain ⟨hi,hcenter,hterm⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  have e := sector_interior_unique p u.val hcenter hterm i j hi (edge_right_vertex hj)
  subst j
  exact (actual_terminal_in_sector_iff p i i).mp (edge_left_vertex hj) rfl

theorem sector_internal_not_center_edge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i : Fin 3)
    (u : sectorInterior p i) :
    ¬ IsEdge H (a,b,s) u.val := by
  intro h
  obtain ⟨k,hk⟩ := (actual_center_neighbors p u.val).mp h
  exact ((sectorInterior_mem_iff p i u.val).mp u.property).2.2 k hk

theorem sector_internal_cross_noedge {H : Finset Cell} {a b : ℤ} {s : Bool}
    (p : SectorPartition (coreCells a b s) H) (i j : Fin 3) (hne : i≠j)
    (u : sectorInterior p i) (v : sectorInterior p j) : ¬ IsEdge H u.val v.val := by
  obtain ⟨hi,huc,hut⟩ := (sectorInterior_mem_iff p i u.val).mp u.property
  obtain ⟨hj,hvc,hvt⟩ := (sectorInterior_mem_iff p j v.val).mp v.property
  exact no_cross_sector_internal_edge p u.val v.val huc hut hvc hvt i j hne hi hj


end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
end



section

namespace Astra2.BenzenoidTerminalCoordinates
open Finset
abbrev CornerClassification : Prop :=
  ∀ (c : Cell) (v : Vertex), v∈corners c ↔ c∈cellsOf v

def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))

instance decidableLace (u v : Vertex) : Decidable (lace u v) := by
  unfold lace
  infer_instance

instance decidableOpposite (a b : ℤ) (u v : Vertex) : Decidable (oppositeOnCell a b u v) := by
  unfold oppositeOnCell
  infer_instance

abbrev OriginCorner := {v : Vertex // v∈corners (0,0)}

/-- Finite physical fact: among the six literal corners of the origin,
two distinct corners of the same colour force a third complete
elementary triangle inside the union of the first two. -/
theorem origins_shared_same_colour_third :
    ∀ u v : OriginCorner,u.val≠v.val→u.val.2.2=v.val.2.2→
      ∃ w : OriginCorner,cellsOf w.val⊆cellsOf u.val∪cellsOf v.val ∧
        w.val≠u.val ∧ w.val≠v.val := by
  decide +kernel

/-- The different-colour nonadjacent pairs among the same six actual
corners are precisely the three opposite unordered pairs. -/
theorem origins_nonadjacent_opposite :
    ∀ u v : OriginCorner,u.val≠v.val→¬lace u.val v.val→u.val.2.2≠v.val.2.2→
      oppositeOnCell 0 0 u.val v.val := by
  decide +kernel

lemma untranslate_origin_corner (a b : ℤ) (v : Vertex) (hv : v∈corners (a,b)) :
    terminalUntranslate a b v∈corners (0,0) := by
  let E := terminalTranslateEmbedding a b
  have he : E (terminalUntranslate a b v)=v := terminalTranslate_untranslate a b v
  have hc : terminalCellTranslate a b (0,0)=(a,b) := by simp [terminalCellTranslate]
  apply (Finset.mem_map' E).mp
  rw [←terminalCorners_translate,hc,he]
  exact hv

lemma terminalLace_translate (a b : ℤ) (u v : Vertex) :
    lace (terminalTranslate a b u) (terminalTranslate a b v) ↔ lace u v := by
  have heq : terminalTranslate a b u≠terminalTranslate a b v ↔ u≠v :=
    ⟨fun h e=>h (congrArg (terminalTranslate a b) e),
      fun h e=>h (terminalTranslate_injective a b e)⟩
  simp only [lace,terminalCellsOf_translate,←Finset.map_inter,Finset.card_map,heq]

theorem shared_same_colour_forces_third (hcorner : CornerClassification) (H : Finset Cell)
    (c : Cell) (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hcu : c∈cellsOf u) (hcv : c∈cellsOf v) (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  rcases c with ⟨a,b⟩
  let U : OriginCorner := ⟨terminalUntranslate a b u,
    untranslate_origin_corner a b u ((hcorner (a,b) u).mpr hcu)⟩
  let V : OriginCorner := ⟨terminalUntranslate a b v,
    untranslate_origin_corner a b v ((hcorner (a,b) v).mpr hcv)⟩
  have hU : terminalTranslate a b U.val=u := terminalTranslate_untranslate a b u
  have hV : terminalTranslate a b V.val=v := terminalTranslate_untranslate a b v
  have hn : U.val≠V.val := fun h=>hne (hU.symm.trans ((congrArg (terminalTranslate a b) h).trans hV))
  have hc : U.val.2.2=V.val.2.2 := hcol
  obtain ⟨W,hsub,hWU,hWV⟩ := origins_shared_same_colour_third U V hn hc
  refine ⟨terminalTranslate a b W.val,?_,?_,?_⟩
  · rw [terminalCellsOf_translate]
    intro c hc
    obtain ⟨d,hd,he⟩ := Finset.mem_map.mp hc
    have H := hsub hd
    rw [Finset.mem_union] at H
    rcases H with h|h
    · apply hu
      rw [←hU,terminalCellsOf_translate,←he]
      exact Finset.mem_map_of_mem (terminalCellTranslateEmbedding a b) h
    · apply hv
      rw [←hV,terminalCellsOf_translate,←he]
      exact Finset.mem_map_of_mem (terminalCellTranslateEmbedding a b) h
  · intro h
    exact hWU (terminalTranslate_injective a b (h.trans hU.symm))
  · intro h
    exact hWV (terminalTranslate_injective a b (h.trans hV.symm))

lemma oppositeOnCell_translate (a b : ℤ) (u v : Vertex)
    (h : oppositeOnCell 0 0 u v) :
    oppositeOnCell a b (terminalTranslate a b u) (terminalTranslate a b v) := by
  unfold oppositeOnCell at h ⊢
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [terminalTranslate,sub_eq_add_neg]

theorem two_shared_nonadjacent_opposite (hcorner : CornerClassification)
    (_hup : UpClassification) (_hdown : DownClassification) (H : Finset Cell)
    (a b : ℤ) (u v : Vertex) (hu : cellsOf u⊆H) (hv : cellsOf v⊆H)
    (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  have hcol : u.2.2≠v.2.2 := by
    intro h
    obtain ⟨w,hw,hwu,hwv⟩ := shared_same_colour_forces_third hcorner H (a,b) u v hu hv hcu hcv hne h
    exact (huniq w hw).elim hwu hwv
  let U : OriginCorner := ⟨terminalUntranslate a b u,
    untranslate_origin_corner a b u ((hcorner (a,b) u).mpr hcu)⟩
  let V : OriginCorner := ⟨terminalUntranslate a b v,
    untranslate_origin_corner a b v ((hcorner (a,b) v).mpr hcv)⟩
  have hU : terminalTranslate a b U.val=u := terminalTranslate_untranslate a b u
  have hV : terminalTranslate a b V.val=v := terminalTranslate_untranslate a b v
  have hn : U.val≠V.val := fun h=>hne (hU.symm.trans ((congrArg (terminalTranslate a b) h).trans hV))
  have hnl : ¬lace U.val V.val := by
    intro h
    have H := (terminalLace_translate a b U.val V.val).mpr h
    rw [hU,hV] at H
    exact hnot H
  have hc : U.val.2.2≠V.val.2.2 := hcol
  have H := oppositeOnCell_translate a b U.val V.val (origins_nonadjacent_opposite U V hn hnl hc)
  rwa [hU,hV] at H

end Astra2.BenzenoidTerminalCoordinates
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- Two distinct complete cell triangles using same-colour corners of
one common hexagon automatically contain a third complete triangle.
This excludes same-colour shared-cell configurations for exactly two
interior vertices, without a size restriction. -/
theorem shared_same_colour_forces_third (H : Finset Cell) (c : Cell) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : c∈cellsOf u) (hcv : c∈cellsOf v)
    (hne : u≠v) (hcol : u.2.2=v.2.2) :
    ∃ w : Vertex,cellsOf w⊆H ∧ w≠u ∧ w≠v := by
  exact Astra2.BenzenoidTerminalCoordinates.shared_same_colour_forces_third
    (by intro c v; exact corner_iff c v) H c u v hu hv hcu hcv hne hcol

def oppositeOnCell (a b : ℤ) (u v : Vertex) : Prop :=
  (u=(a,b,true) ∧ v=(a-1,b-1,false)) ∨
  (u=(a-1,b,true) ∧ v=(a,b-1,false)) ∨
  (u=(a,b-1,true) ∧ v=(a-1,b,false)) ∨
  (v=(a,b,true) ∧ u=(a-1,b-1,false)) ∨
  (v=(a-1,b,true) ∧ u=(a,b-1,false)) ∨
  (v=(a,b-1,true) ∧ u=(a-1,b,false))

/-- The nonadjacent, non-disjoint two-triple case has precisely opposite
corners of the common cell, not a second same-colour configuration. -/
theorem two_shared_nonadjacent_opposite (H : Finset Cell) (a b : ℤ) (u v : Vertex)
    (hu : cellsOf u⊆H) (hv : cellsOf v⊆H) (hcu : (a,b)∈cellsOf u) (hcv : (a,b)∈cellsOf v)
    (hne : u≠v) (hnot : ¬lace u v)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=u∨w=v) : oppositeOnCell a b u v := by
  exact Astra2.BenzenoidTerminalCoordinates.two_shared_nonadjacent_opposite
    (by intro c w; exact corner_iff c w) (by intro x y w; exact lace_up x y w)
    (by intro x y w; exact lace_down x y w) H a b u v hu hv hcu hcv hne hnot huniq

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- Two complete triangles meeting in one common vertex, no extra
adjacencies among their four tips. -/
def figureEightAdj (i j : Fin 5) : Prop :=
  i≠j ∧ (i=0∨j=0∨(i=1∧j=2)∨(i=2∧j=1)∨(i=3∧j=4)∨(i=4∧j=3))

/-- If every cycle lies in a genuine figure-eight core, delete its two
tip-tip edges. The remaining graph is a genuine spanning tree. -/
theorem figure_eight_delete_two_tree {V : Type*} (G : SimpleGraph V)
    (hconn : G.Connected) (r : Fin 5 → V) (hr : Function.Injective r)
    (hcore : ∀ i j,G.Adj (r i) (r j) ↔ figureEightAdj i j)
    (hcycle : ∀ u : V,∀ p : G.Walk u u,p.IsCycle →
      ∀ a b,p.toSubgraph.Adj a b → (∃ i,a=r i) ∧ (∃ j,b=r j)) :
    ((G.deleteEdges {s(r 1,r 2)}).deleteEdges {s(r 3,r 4)}).IsTree := by
  classical
  let G1 := G.deleteEdges {s(r 1,r 2)}
  let G2 := G1.deleteEdges {s(r 3,r 4)}
  have spoke1 (i : Fin 5) (hi : i≠0) : G1.Adj (r 0) (r i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(hcore 0 i).mpr ⟨hi.symm,Or.inl rfl⟩,?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have spoke2 (i : Fin 5) (hi : i≠0) : G2.Adj (r 0) (r i) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨spoke1 i hi,?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have hnb1 : ¬G.IsBridge s(r 1,r 2) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact (spoke1 1 (by decide)).symm.reachable.trans (spoke1 2 (by decide)).reachable
  have hc1 : G1.Connected := hconn.connected_delete_edge_of_not_isBridge hnb1
  have hnb2 : ¬G1.IsBridge s(r 3,r 4) := by
    rw [SimpleGraph.isBridge_iff,not_not]
    exact (spoke2 3 (by decide)).symm.reachable.trans (spoke2 4 (by decide)).reachable
  refine ⟨hc1.connected_delete_edge_of_not_isBridge hnb2,?_⟩
  intro u p hp
  have hle1 : G1≤G := SimpleGraph.deleteEdges_le _
  have hle2 : G2≤G1 := SimpleGraph.deleteEdges_le _
  have hle := hle2.trans hle1
  have hp' : (p.mapLe hle).IsCycle :=
    (SimpleGraph.Walk.isCycle_map_iff_of_injective (f:=SimpleGraph.Hom.ofLE hle)
      (fun a b h=>h)).mpr hp
  have no12 : ¬G2.Adj (r 1) (r 2) := fun h=>
    (SimpleGraph.deleteEdges_adj.mp (SimpleGraph.deleteEdges_adj.mp h).1).2 (Set.mem_singleton _)
  have no34 : ¬G2.Adj (r 3) (r 4) := fun h=>
    (SimpleGraph.deleteEdges_adj.mp h).2 (Set.mem_singleton _)
  have hstar (a b : V) (hab : p.toSubgraph.Adj a b) (ha : a≠r 0) : b=r 0 := by
    obtain ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩ :=
      hcycle u (p.mapLe hle) hp' a b ((SimpleGraph.Walk.adj_toSubgraph_mapLe hle).mpr hab)
    have h := p.toSubgraph.adj_sub hab
    obtain ⟨_,H⟩ := (hcore i j).mp (hle h)
    rcases H with h0|h0|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (ha (congrArg r h0))
    · exact congrArg r h0
    · exact False.elim (no12 h)
    · exact False.elim (no12 h.symm)
    · exact False.elim (no34 h)
    · exact False.elim (no34 h.symm)
  have hfirst := p.toSubgraph_adj_snd hp.not_nil
  obtain ⟨a,ha,hsup⟩ : ∃ a : V,a≠r 0 ∧ a∈p.support := by
    by_cases h : u=r 0
    · exact ⟨p.snd,fun e=>hfirst.ne (h.trans e.symm),p.mem_support_of_adj_toSubgraph hfirst.symm⟩
    · exact ⟨u,h,p.mem_support_of_adj_toSubgraph hfirst⟩
  have hsub : p.toSubgraph.neighborSet a⊆({r 0}:Set V) := by
    intro b hb
    exact Set.mem_singleton_iff.mpr (hstar a b hb ha)
  have hc := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [hp.ncard_neighborSet_toSubgraph_eq_two hsup,Set.ncard_singleton] at hc
  omega

end Astra2.BenzenoidSeparated
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph

                                                                 
                                                       
def sharedCore (a b : ℤ) (k : Fin 3) : Fin 5 → Cell :=
  if k=0 then ![(a,b),(a+1,b),(a,b+1),(a-1,b),(a,b-1)]
  else if k=1 then ![(a,b),(a-1,b),(a-1,b+1),(a+1,b-1),(a+1,b)]
  else ![(a,b),(a,b-1),(a+1,b-1),(a-1,b+1),(a,b+1)]

def sharedLeft (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a,b,true),(a-1,b,true),(a,b-1,true)] k
def sharedRight (a b : ℤ) (k : Fin 3) : Vertex :=
  ![(a-1,b-1,false),(a,b-1,false),(a-1,b,false)] k

lemma sharedCore_injective (a b : ℤ) (k : Fin 3) : Function.Injective (sharedCore a b k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [sharedCore,Prod.mk.injEq] <;> omega

lemma sharedCore_left (a b : ℤ) (k : Fin 3) :
    cellsOf (sharedLeft a b k)={sharedCore a b k 0,sharedCore a b k 1,sharedCore a b k 2} := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases k <;> simp [sharedLeft,sharedCore,cellsOf,Prod.mk.injEq] <;> omega

lemma sharedCore_right (a b : ℤ) (k : Fin 3) :
    cellsOf (sharedRight a b k)={sharedCore a b k 0,sharedCore a b k 3,sharedCore a b k 4} := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases k <;> simp [sharedRight,sharedCore,cellsOf,Prod.mk.injEq] <;> omega

lemma sharedCore_image (a b : ℤ) (k : Fin 3) :
    Finset.univ.image (sharedCore a b k)=cellsOf (sharedLeft a b k)∪cellsOf (sharedRight a b k) := by
  rw [sharedCore_left,sharedCore_right]
  ext c
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro ((rfl|rfl|rfl)|(rfl|rfl|rfl))
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩

lemma sharedCore_adj (a b : ℤ) (k : Fin 3) (i j : Fin 5) :
    cellGraph.Adj (sharedCore a b k i) (sharedCore a b k j) ↔ figureEightAdj i j := by
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [sharedCore,figureEightAdj,grid_neighbors,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Partition a physical cell set by three designated disjoint base clusters
    in a single-edge graft history. Cross-cluster adjacencies remain original root edges. -/
structure ClusterPartition (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell) where
  part : Fin 3 → Finset Cell
  graft : ∀ i, GraftedCells (base i) (part i)
  root_mem : ∀ i,core i∈part i
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem cluster_partition_of_graft (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell)
    (C H : Finset Cell)
    (hroot : ∀ i,core i∈base i)
    (hcover : ∀ c,c∈C↔∃ i,c∈base i)
    (hdisj : ∀ i j,i≠j→Disjoint (base i) (base j))
    (hcross : ∀ i j,i≠j→∀ u∈base i,∀ v∈base j,
      cellGraph.Adj u v→u=core i∧v=core j)
    (h : GraftedCells C H) : Nonempty (ClusterPartition base core H) := by
  classical
  induction h with
  | base => exact ⟨⟨base,fun _=>GraftedCells.base,hroot,hcover,hdisj,hcross⟩⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : Fin 3 → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : Fin 3) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : Fin 3) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : Fin 3) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : Fin 3) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro j
      exact (inNew j _).mpr (Or.inl (p.root_mem j))
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

def leftA (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).1
def leftB (a b : ℤ) (k : Fin 3) : ℤ := (sharedLeft a b k).2.1

def sharedIndex (k : Fin 3) : Fin 3 := ![2,0,1] k

def sharedBase (a b : ℤ) (k : Fin 3) (i : Fin 3) : Finset Cell :=
  if i=sharedIndex k then cellsOf (sharedRight a b k)
  else {coreCells (leftA a b k) (leftB a b k) true i}

lemma sharedLeft_coords (a b : ℤ) (k : Fin 3) :
    sharedLeft a b k=(leftA a b k,leftB a b k,true) := by
  fin_cases k <;> rfl

lemma sharedIndex_root (a b : ℤ) (k : Fin 3) :
    coreCells (leftA a b k) (leftB a b k) true (sharedIndex k)=(a,b) := by
  fin_cases k <;> simp [leftA,leftB,sharedLeft,sharedIndex,coreCells]

lemma sharedBase_root (a b : ℤ) (k i : Fin 3) :
    coreCells (leftA a b k) (leftB a b k) true i∈sharedBase a b k i := by
  fin_cases k <;> fin_cases i <;>
    simp [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf]

lemma sharedBase_cover (a b : ℤ) (k : Fin 3) (c : Cell) :
    c∈Finset.univ.image (sharedCore a b k)↔∃ i : Fin 3,c∈sharedBase a b k i := by
  rw [sharedCore_image]
  obtain ⟨x,y⟩ := c
  fin_cases k <;>
    simp [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma sharedBase_disj (a b : ℤ) (k i j : Fin 3) (hij : i≠j) :
    Disjoint (sharedBase a b k i) (sharedBase a b k j) := by
  apply Finset.disjoint_left.mpr
  intro c hc hd
  obtain ⟨x,y⟩ := c
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      Prod.mk.injEq] <;> omega

lemma sharedBase_cross (a b : ℤ) (k i j : Fin 3) (hij : i≠j)
    (u : Cell) (hu : u∈sharedBase a b k i) (v : Cell) (hv : v∈sharedBase a b k j)
    (he : cellGraph.Adj u v) :
    u=coreCells (leftA a b k) (leftB a b k) true i ∧
    v=coreCells (leftA a b k) (leftB a b k) true j := by
  obtain ⟨x,y⟩ := u
  obtain ⟨z,w⟩ := v
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp_all [sharedBase,sharedIndex,leftA,leftB,sharedLeft,sharedRight,coreCells,cellsOf,
      grid_neighbors,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end








section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
end Astra2.BenzenoidTwoAdjacent

end

section

namespace Astra2.BenzenoidTwoAdjacent

lemma phase_star (u : ℝ) : star (phase u) = phase (-u) := by
  apply Complex.ext
  · simp only [Complex.star_def,Complex.conj_re,phase_re,Real.cos_neg]
  · simp only [Complex.star_def,Complex.conj_im,phase_im,Real.sin_neg]

lemma same_phase_exists (z : ℂ) : ∃ φ : ℝ,z=-(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (-z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg] at H
  change (‖z‖:ℂ)*phase (Complex.arg (-z))= -z at H
  linear_combination H

lemma cross_phase_exists (z : ℂ) : ∃ φ : ℝ,z= -Complex.I*(‖z‖:ℂ)*phase φ := by
  refine ⟨Complex.arg (Complex.I*z),?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I (Complex.I*z)
  rw [norm_mul,Complex.norm_I,one_mul] at H
  change (‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))=Complex.I*z at H
  calc
    _ = -Complex.I*(Complex.I*z) := by rw [←mul_assoc,neg_mul,←pow_two,Complex.I_sq]; ring
    _ = -Complex.I*((‖z‖:ℂ)*phase (Complex.arg (Complex.I*z))) :=
      congrArg (fun q : ℂ => -Complex.I*q) H.symm
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent
end




section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

                                                                        
                                                 
def CrossValid (x : ℝ) (s : SectorData) : Prop :=
  0<s.D ∧ 0≤ s.α ∧ 0≤ s.β ∧ 0≤ s.b ∧
  s.b^2≤x*s.α ∧ s.b^2≤x*s.β

end Astra2.BenzenoidTwoAdjacent

end

section
namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

                                                                    
                                                                        
                                     
theorem cross_two_det_formula (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det = (((S 0 0).re*(S 1 1).re+‖S 0 1‖^2:ℝ):ℂ) := by
  have H10 : S 1 0= -star (S 0 1) := by
    calc
      _ = star (star (S 1 0)) := by simp
      _ = _ := by rw [hskew,star_neg]
  rw [Matrix.det_fin_two,H10,mul_neg,sub_neg_eq_add,Complex.star_def,Complex.mul_conj,
    real_of_complex_nonneg _ (hdiag 0),real_of_complex_nonneg _ (hdiag 1),Complex.normSq_eq_norm_sq]
  push_cast
  rfl

lemma cross_two_det_re (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i, 0≤S i i) (hskew : star (S 1 0) = -S 0 1) :
    S.det.re=(S 0 0).re*(S 1 1).re+‖S 0 1‖^2 := by
  rw [cross_two_det_formula S hdiag hskew,Complex.ofReal_re]

                                                                        
                                                                         
                                                                           
end Astra2.BenzenoidTwoAdjacent

end

section

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Resolvent of a skew-Hermitian shift has both row and column Gram
 matrices equal to its Hermitian real part.  This is the exact estimate
 needed for opposite-colour terminal neighbors; they need not be distinct. -/
theorem inverse_gram_both {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) :
    D⁻¹+(D⁻¹)ᴴ=D⁻¹*(D⁻¹)ᴴ+D⁻¹*(D⁻¹)ᴴ ∧
    D⁻¹+(D⁻¹)ᴴ=(D⁻¹)ᴴ*D⁻¹+(D⁻¹)ᴴ*D⁻¹ := by
  let R := D⁻¹
  have hRD : R*D=1 := Matrix.nonsing_inv_mul D hD
  have hDR : D*R=1 := Matrix.mul_nonsing_inv D hD
  have hDR' : Dᴴ*Rᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hRD
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  have hRD' : Rᴴ*Dᴴ=1 := by
    have H := congrArg Matrix.conjTranspose hDR
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using H
  change R+Rᴴ=R*Rᴴ+R*Rᴴ ∧ R+Rᴴ=Rᴴ*R+Rᴴ*R
  constructor
  · calc
      R+Rᴴ = R*(D+Dᴴ)*Rᴴ := by rw [mul_add,add_mul,hRD,one_mul,mul_assoc R Dᴴ Rᴴ,hDR',mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]
  · calc
      R+Rᴴ = Rᴴ*(D+Dᴴ)*R := by rw [mul_add,add_mul,hRD',one_mul,mul_assoc Rᴴ D R,hDR,mul_one,add_comm]
      _ = _ := by rw [hreal,mul_add,mul_one,add_mul]

lemma row_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((R*Rᴴ) i i).re = ∑ j, ‖R i j‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma col_gram_re {ι : Type*} [Fintype ι] (R : Matrix ι ι ℂ) (i : ι) :
    ((Rᴴ*R) i i).re = ∑ j, ‖R j i‖^2 := by
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.conjTranspose_apply,Complex.star_def,mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (hD : IsUnit D.det)
    (hreal : D+Dᴴ=(1:Matrix ι ι ℂ)+(1:Matrix ι ι ℂ)) (i j : ι) :
    ‖D⁻¹ i j‖^2 ≤ (D⁻¹ i i).re ∧
      ‖D⁻¹ i j‖^2 ≤ (D⁻¹ j j).re := by
  let R := D⁻¹
  obtain ⟨hrow,hcol⟩ := inverse_gram_both D hD hreal
  have hr := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) hrow
  have hc := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) hcol
  change (R i i + Rᴴ i i).re = ((R*Rᴴ) i i+(R*Rᴴ) i i).re at hr
  change (R j j + Rᴴ j j).re = ((Rᴴ*R) j j+(Rᴴ*R) j j).re at hc
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    row_gram_re] at hr
  simp only [Complex.add_re,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_re,
    col_gram_re] at hc
  have Hi : ‖R i j‖^2 ≤ ∑ k, ‖R i k‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R i k‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ j)
  have Hj : ‖R i j‖^2 ≤ ∑ k, ‖R k j‖^2 :=
    Finset.single_le_sum (f:=fun k=>‖R k j‖^2) (fun k _=>sq_nonneg _) (Finset.mem_univ i)
  exact ⟨by linarith only [Hi,hr],by linarith only [Hj,hc]⟩

end Astra2.BenzenoidTwoAdjacent
end





section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

/-- Partition the actual physical cell set by any finite root collection of its
    single-edge graft history. All inter-sector adjacencies are original core edges. -/
structure SectorPartitionGeneral {ι : Type*} (core : ι → Cell) (H : Finset Cell) where
  part : ι → Finset Cell
  graft : ∀ i, GraftedCells {core i} (part i)
  cover : ∀ c, c∈H ↔ ∃ i, c∈part i
  disj : ∀ i j, i≠j → Disjoint (part i) (part j)
  cross : ∀ i j, i≠j → ∀ u∈part i, ∀ v∈part j,
    cellGraph.Adj u v → u=core i ∧ v=core j

theorem sector_partition_of_graft_general {ι : Type*} [Fintype ι] (core : ι → Cell)
    (hc : Function.Injective core) (H : Finset Cell)
    (h : GraftedCells (Finset.univ.image core) H) :
    Nonempty (SectorPartitionGeneral core H) := by
  classical
  induction h with
  | base =>
    refine ⟨⟨(fun i => {core i}), (fun _ => GraftedCells.base), ?_, ?_, ?_⟩⟩
    · intro c
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
      · rintro ⟨i,h⟩; exact ⟨i,h.symm⟩
    · intro i j hij
      simp [hc.ne hij]
    · intro i j hij u hu v hv hadj
      simp only [Finset.mem_singleton] at hu hv
      exact ⟨hu,hv⟩
  | add S c h hnew hneighbor ih =>
    obtain ⟨p⟩ := ih
    obtain ⟨d,hd,hunique⟩ := hneighbor
    obtain ⟨i,hi⟩ := (p.cover d).mp hd.1
    let part' : ι → Finset Cell := fun j =>
      if j=i then insert c (p.part j) else p.part j
    have oldSub (j : ι) : p.part j ⊆ S :=
      fun w hw => (p.cover w).mpr ⟨j,hw⟩
    have hcnot (j : ι) : c∉p.part j :=
      fun h => hnew (oldSub j h)
    have inNew (j : ι) (w : Cell) :
        w∈part' j ↔ w∈p.part j ∨ (j=i ∧ w=c) := by
      by_cases h : j=i <;> simp [part',h] <;> tauto
    have forb (j : ι) (hj : j≠i) (w : Cell) (hw : w∈p.part j)
        (hadj : cellGraph.Adj c w) : False := by
      have e := hunique w ⟨oldSub j hw,hadj⟩
      rw [e] at hw
      exact Finset.disjoint_left.mp (p.disj j i hj) hw hi
    refine ⟨⟨part', ?_, ?_, ?_, ?_⟩⟩
    · intro j
      by_cases h : j=i
      · subst j
        simp only [part',if_pos rfl]
        apply GraftedCells.add _ _ (p.graft i) (hcnot i)
        refine ⟨d,⟨hi,hd.2⟩,?_⟩
        rintro w ⟨hw,ha⟩
        exact hunique w ⟨oldSub i hw,ha⟩
      · simpa [part',h] using p.graft j
    · intro w
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl|hw)
        · exact ⟨i,(inNew _ _).mpr (Or.inr ⟨rfl,rfl⟩)⟩
        · obtain ⟨j,hj⟩ := (p.cover _).mp hw
          exact ⟨j,(inNew _ _).mpr (Or.inl hj)⟩
      · rintro ⟨j,hj⟩
        rcases (inNew _ _).mp hj with h|⟨_,rfl⟩
        · exact Or.inr (oldSub _ h)
        · exact Or.inl rfl
    · intro j k hjk
      apply Finset.disjoint_left.mpr
      intro w hw hv
      rcases (inNew _ _).mp hw with hwo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact Finset.disjoint_left.mp (p.disj j k hjk) hwo hvo
        · exact hcnot j hwo
      · rcases (inNew _ _).mp hv with hvo|⟨hki,_⟩
        · exact hcnot k hvo
        · exact hjk (hji.trans hki.symm)
    · intro j k hjk u hu v hv hadj
      rcases (inNew _ _).mp hu with huo|⟨hji,rfl⟩
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact p.cross j k hjk u huo v hvo hadj
        · exact False.elim (forb j (by rw [←hki]; exact hjk) u huo hadj.symm)
      · rcases (inNew _ _).mp hv with hvo|⟨hki,rfl⟩
        · exact False.elim (forb k (by rw [←hji]; exact hjk.symm) v hvo hadj)
        · exact False.elim (hjk (hji.trans hki.symm))


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

                                                                       
                                                                                 
def pairLower (a b : ℤ) (o : Fin 3) : Vertex :=
  ![(a,b,false),(a,b-1,false),(a-1,b,false)] o

def pairRoot (a b : ℤ) (o : Fin 3) : Fin 4 → Cell :=
  ![![(a,b),(a+1,b+1),(a+1,b),(a,b+1)],
    ![(a,b+1),(a+1,b-1),(a,b),(a+1,b)],
    ![(a+1,b),(a-1,b+1),(a,b),(a,b+1)]] o

                                                                               
lemma pairRoot_image (a b : ℤ) (o : Fin 3) :
    Finset.univ.image (pairRoot a b o) = cellsOf (a,b,true)∪cellsOf (pairLower a b o) := by
  ext c
  obtain ⟨i,j⟩ := c
  fin_cases o <;>
    simp [pairRoot,pairLower,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma pairRoot_injective (a b : ℤ) (o : Fin 3) : Function.Injective (pairRoot a b o) := by
  intro i j h
  fin_cases o <;> fin_cases i <;> fin_cases j <;> simp_all [pairRoot,Prod.mk.injEq] <;> omega

lemma pairRoot_adj (a b : ℤ) (o : Fin 3) (i j : Fin 4) :
    cellGraph.Adj (pairRoot a b o i) (pairRoot a b o j) ↔
      i≠j ∧ ¬(i=0 ∧ j=1) ∧ ¬(i=1 ∧ j=0) := by
  fin_cases o <;> fin_cases i <;> fin_cases j <;>
    simp [pairRoot,grid_neighbors,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

noncomputable def pairGauge (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) :
    Vertex → Vertex → ℝ := fun u v=>θ u v-g u+g v

lemma pairGauge_antisymm (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) : ∀ u v,pairGauge θ g v u= -pairGauge θ g u v := by
  intro u v
  unfold pairGauge
  rw [hθ]
  ring

lemma pairGauge_phase (θ : Vertex → Vertex → ℝ) (g : Vertex → ℝ) (u v : Vertex) :
    phaseZ (pairGauge θ g) u v =
      (Complex.exp (Complex.I*(g u:ℂ)))⁻¹ * phaseZ θ u v * Complex.exp (Complex.I*(g v:ℂ)) := by
  unfold pairGauge phaseZ
  push_cast
  rw [show Complex.I*((θ u v:ℂ)-(g u:ℂ)+(g v:ℂ)) =
    -(Complex.I*(g u:ℂ))+Complex.I*(θ u v:ℂ)+Complex.I*(g v:ℂ) by ring,
    Complex.exp_add,Complex.exp_add,Complex.exp_neg]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

/-! Reuse the genuine original verified phase, cross contraction,
cross determinant invariant and gauge modules. This import-only
aggregation introduces no new mathematical declaration. -/
end

section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Positive diagonal weights introduced by eliminating an attached physical
component can be normalized by a real diagonal congruence. -/
noncomputable def fluxScale {ι : Type*} [DecidableEq ι] (r : ι → ℝ) :
    Matrix ι ι ℂ := Matrix.diagonal (fun i=>(r i:ℂ))

noncomputable def fluxNormalize {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ) :
    Matrix ι ι ℂ := fun i j=>((r i:ℂ)⁻¹)*A i j*((r j:ℂ)⁻¹)

noncomputable def weightedShift {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ)
    (r : ι → ℝ) (t : ℝ) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>((r i^2:ℝ):ℂ))+(Complex.I*(t:ℂ)) • A

lemma fluxNormalize_hermitian {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (hA : A.IsHermitian) : (fluxNormalize A r).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,fluxNormalize,star_mul,star_inv₀,Complex.star_def,Complex.conj_ofReal]
  rw [← Complex.star_def,hA.apply i j]
  ring

lemma fluxNormalize_same_color {ι : Type*} (A : Matrix ι ι ℂ) (r : ι → ℝ)
    (color : ι → Bool) (hz : ∀ i j,color i=color j→A i j=0) :
    ∀ i j,color i=color j→fluxNormalize A r i j=0 := by
  intro i j h
  simp [fluxNormalize,hz i j h]

lemma fluxScale_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) (hr : ∀ i, r i≠0) :
    fluxScale r*fluxScale (fun i=>(r i)⁻¹)=1 ∧
    fluxScale (fun i=>(r i)⁻¹)*fluxScale r=1 := by
  constructor <;> ext i j <;> by_cases he : i=j <;> simp [fluxScale,Matrix.diagonal_mul,Matrix.one_apply, he,hr i,hr j]

theorem weightedShift_normalize {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,r i≠0) (t : ℝ) :
    weightedShift A r t=fluxScale r*(1+(Complex.I*(t:ℂ)) • fluxNormalize A r)*fluxScale r := by
  ext i j
  simp only [weightedShift,fluxScale,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.add_apply,Matrix.smul_apply,fluxNormalize,Matrix.one_apply,Matrix.diagonal_apply]
  have hi : (r i:ℂ)≠0 := by exact_mod_cast hr i
  have hj : (r j:ℂ)≠0 := by exact_mod_cast hr j
  have hi' : (r i:ℂ)*(r i:ℂ)⁻¹=1 := mul_inv_cancel₀ hi
  have hj' : (r j:ℂ)*(r j:ℂ)⁻¹=1 := mul_inv_cancel₀ hj
  by_cases h : i=j
  · subst j
    simp only [if_pos rfl]
    push_cast
    calc
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i := rfl
      _ = (r i:ℂ)^2+Complex.I*(t:ℂ)*A i i*((r i:ℂ)*(r i:ℂ)⁻¹)^2 := by rw [hi']; ring
      _ = _ := by ring
  · simp only [if_neg h,zero_add]
    calc
      _ = Complex.I*(t:ℂ)*A i j*((r i:ℂ)*(r i:ℂ)⁻¹)*((r j:ℂ)*(r j:ℂ)⁻¹) := by rw [hi',hj'];ring
      _ = _ := by ring

theorem weightedShift_det_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    0<(weightedShift A r t).det := by
  have hp := bipartite_det_positive (fluxNormalize A r) color s
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t
  have hL : 0<(fluxScale r).det := by
    unfold fluxScale
    rw [Matrix.det_diagonal,←Complex.ofReal_prod]
    exact_mod_cast Finset.prod_pos (fun i _=>hr i)
  rw [weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t,Matrix.det_mul,Matrix.det_mul]
  exact mul_pos (mul_pos hL hp) hL

theorem weightedShift_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) :
    (weightedShift A r t)⁻¹=fluxScale (fun i=>(r i)⁻¹)*
      (1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹*fluxScale (fun i=>(r i)⁻¹) := by
  let L := fluxScale r
  let J := fluxScale (fun i=>(r i)⁻¹)
  let N := (1+(Complex.I*(t:ℂ)) • fluxNormalize A r : Matrix ι ι ℂ)
  have hn : IsUnit N.det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (bipartite_det_positive (fluxNormalize A r) color s (fluxNormalize_hermitian A r hA)
      (fluxNormalize_same_color A r color hz) t))
  have hd : IsUnit (weightedShift A r t).det := isUnit_iff_ne_zero.mpr (ne_of_gt
    (weightedShift_det_positive A r hr color s hA hz t))
  have hm : weightedShift A r t=L*N*L :=
    weightedShift_normalize A r (fun i=>ne_of_gt (hr i)) t
  have hlj : L*J=1 := (fluxScale_cancel r (fun i=>ne_of_gt (hr i))).1
  have hnn : N*N⁻¹=1 := Matrix.mul_nonsing_inv N hn
  have hright : weightedShift A r t*(J*N⁻¹*J)=1 := by
    rw [hm]
    calc
      _=L*(N*(L*J)*N⁻¹)*J := by noncomm_ring
      _=1 := by rw [hlj,mul_one,hnn,mul_one,hlj]
  calc
    _=(weightedShift A r t)⁻¹*1 := by simp
    _=(weightedShift A r t)⁻¹*(weightedShift A r t*(J*N⁻¹*J)) := by rw [hright]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- A real coordinate contraction preserves the positive-contraction
interval; this handles added diagonal load from another region. -/
theorem diagonal_scale_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : P.PosSemidef) (hQ : (1-P).PosSemidef)
    (r : ι → ℝ) (hr : ∀ i,1≤r i) :
    (fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef ∧
    (1-fluxScale (fun i=>(r i)⁻¹)*P*fluxScale (fun i=>(r i)⁻¹)).PosSemidef := by
  let J := fluxScale (fun i=>(r i)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have h1 := hP.conjTranspose_mul_mul_same J
  rw [hj] at h1
  have h2 := hQ.conjTranspose_mul_mul_same J
  rw [hj] at h2
  have h3 : (1-J*J).PosSemidef := by
    have H : 1-J*J=Matrix.diagonal (fun i=>((1-(r i)⁻¹^2:ℝ):ℂ)) := by
      ext i j
      by_cases h : i=j
      · subst j; simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,pow_two]
      · simp [J,fluxScale,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.one_apply,h]
    rw [H]
    apply Matrix.PosSemidef.diagonal
    intro i
    have hp : 0≤(r i)⁻¹ := inv_nonneg.mpr (by linarith [hr i])
    have hle : (r i)⁻¹≤1 := (inv_le_one₀ (by linarith [hr i])).mpr (hr i)
    change (0:ℂ)≤((1-(r i)⁻¹^2:ℝ):ℂ)
    exact_mod_cast (show 0≤1-(r i)⁻¹^2 by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hle),hle])
  refine ⟨h1,?_⟩
  have he : 1-J*P*J=(1-J*J)+J*(1-P)*J := by noncomm_ring
  rw [he]
  exact h3.add h2

theorem weighted_same_color_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef ∧
    (1-(weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := gram_inverse_contraction C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  have hQ : (1-G.submatrix e e).PosSemidef := by
    have h := hG.2.submatrix e
    convert h using 1
    ext j k
    simp [Matrix.sub_apply,Matrix.submatrix_apply,Matrix.one_apply,he.eq_iff,G]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      fluxScale (fun j=>(r (e j).val)⁻¹)*(G.submatrix e e)*fluxScale (fun j=>(r (e j).val)⁻¹) := by
    ext j k
    rw [weightedShift_inverse A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [bipartite_same_color_inverse (fluxNormalize A r) color s
      (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t (e j) (e k)]
  rw [heq]
  exact diagonal_scale_contraction _ hP hQ _ (fun j=>hr (e j).val)

/-- The weighted internal sector still obeys exactly the same two-terminal
validity cone used in the full one-interior and adjacent-two proofs. -/
theorem weighted_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (he : Function.Injective e)
    (z : Fin 2 → ℂ) (hz' : ∀ j,‖z j‖=1) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef ∧
    (dataOf (weightedShift A r t).det.re
      (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t)).Valid (t^2) := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_contraction A r hr color s hA hz t e he
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have hD := weightedShift_det_positive A r (fun i=>by linarith [hr i]) color s hA hz t
  rw [heq]
  exact ⟨gramSector_posSemidef _ _ _ (sq_nonneg t) hP.1,
    gramSector_dataValid _ _ _ _ (sq_nonneg t) (RCLike.pos_iff.mp hD).1 hz' hP.1 hP.2⟩

end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

                                                                        
                                                                      
noncomputable def loadedAdj {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) : Matrix ι ι ℂ :=
  fun i j=>(w (f i) (f j):ℂ)*physicalAdj H θ f i j

lemma loadedAdj_hermitian {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (w : Vertex → Vertex → ℝ) (hw : ∀ u v,w v u=w u v)
    (f : ι → Vertex) : (loadedAdj H θ w f).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,loadedAdj,star_mul,Complex.star_def,Complex.conj_ofReal,hw]
  rw [←Complex.star_def,(physicalAdj_hermitian H θ hθ f).apply i j]
  ring

lemma loadedAdj_same_color {ι : Type*} (H : Finset Cell) (θ : Vertex → Vertex → ℝ)
    (w : Vertex → Vertex → ℝ) (f : ι → Vertex) (i j : ι)
    (hc : (f i).2.2=(f j).2.2) : loadedAdj H θ w f i j=0 := by
  simp [loadedAdj,physicalAdj_same_color H θ f i j hc]

noncomputable def loadedShift {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) : Matrix ι ι ℂ :=
  weightedShift (loadedAdj H θ w f) (r ∘ f) t

lemma loadedShift_as_weighted {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) :
    loadedShift H θ w r f t =
      WeightedDet.weightedPhaseMatrix (fun i j=>IsEdge H (f i) (f j))
        (fun i j=>if i=j then (r (f i))^2 else t*w (f i) (f j))
        (fun i j=>phaseZ θ (f i) (f j)) := by
  classical
  ext i j
  by_cases h : i=j
  · subst j
    simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,IsEdge,
      Matrix.add_apply,Matrix.smul_apply]
  · by_cases he : IsEdge H (f i) (f j)
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]
      ring
    · simp [loadedShift,weightedShift,loadedAdj,physicalAdj,WeightedDet.weightedPhaseMatrix,h,he,
        Matrix.add_apply,Matrix.smul_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end



section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def unloadedAt (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (u : Vertex) : Prop :=
  r u=1 ∧ ∀ v,w u v=1 ∧ w v u=1

theorem loaded_unloaded_row {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f i)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f j)).1]

theorem loaded_unloaded_col {ι : Type*} [DecidableEq ι] (H : Finset Cell)
    (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (f : ι → Vertex) (t : ℝ) (i j : ι) (h : unloadedAt w r (f j)) :
    loadedShift H θ w r f t i j=physicalShift H θ f t i j := by
  classical
  rw [loadedShift_as_weighted,physicalShift_weighted]
  by_cases e : i=j
  · subst j; simp [WeightedDet.weightedPhaseMatrix,h.1]
  · simp [WeightedDet.weightedPhaseMatrix,e,(h.2 (f i)).2]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end








section
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

                                                                     
                                                                  
                                                                       
                                                                       
theorem two_port_psd_spoke_representation (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hherm : star (S 1 0)=S 0 1)
    (hbound : ‖S 0 1‖^2≤(S 0 0).re*(S 1 1).re) :
    ∃ a b d φ : ℝ,0≤a ∧ 0≤b ∧ 0≤d ∧
      S 0 0=((a^2:ℝ):ℂ) ∧ S 1 1=((b^2+d:ℝ):ℂ) ∧
      S 0 1=((a*b:ℝ):ℂ)*phase φ ∧ S 1 0=star (((a*b:ℝ):ℂ)*phase φ) := by
  let α := (S 0 0).re
  let β := (S 1 1).re
  have ha : 0≤α := (RCLike.nonneg_iff.mp (hdiag 0)).1
  have hb : 0≤β := (RCLike.nonneg_iff.mp (hdiag 1)).1
  have h00 : S 0 0=(α:ℂ) := real_of_complex_nonneg _ (hdiag 0)
  have h11 : S 1 1=(β:ℂ) := real_of_complex_nonneg _ (hdiag 1)
  have h10 : S 1 0=star (S 0 1) := by rw [←hherm,star_star]
  by_cases hα : α=0
  · have H : ‖S 0 1‖^2≤0 := by simpa [α,β,hα] using hbound
    have hn : ‖S 0 1‖=0 := by nlinarith only [H,norm_nonneg (S 0 1)]
    have hz := norm_eq_zero.mp hn
    refine ⟨0,0,β,0,le_rfl,le_rfl,hb,?_,?_,?_,?_⟩
    · rw [h00,hα];norm_num
    · rw [h11];norm_num
    · rw [hz];norm_num
    · rw [h10,hz];norm_num
  let a := Real.sqrt α
  have hapos : 0<a := Real.sqrt_pos.mpr (lt_of_le_of_ne ha (Ne.symm hα))
  have hasq : a^2=α := Real.sq_sqrt ha
  let b := ‖S 0 1‖/a
  have hbn : 0≤b := div_nonneg (norm_nonneg _) hapos.le
  have hab : a*b=‖S 0 1‖ := by unfold b;field_simp [ne_of_gt hapos]
  have hbsq : b^2≤β := by
    unfold b
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos hapos 2)).2
    rw [hasq,mul_comm]
    exact hbound
  obtain ⟨φ,hφ⟩ := same_phase_exists (-(S 0 1))
  have he : S 0 1=(‖S 0 1‖:ℂ)*phase φ := by
    simp only [norm_neg] at hφ
    linear_combination -hφ
  refine ⟨a,b,β-b^2,φ,hapos.le,hbn,sub_nonneg.mpr hbsq,?_,?_,?_,?_⟩
  · rw [h00,hasq]
  · rw [h11,show b^2+(β-b^2)=β by ring]
  · rw [hab];exact he
  · rw [hab,←he,h10]

end Astra2.BenzenoidSeparated

end

section
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

                                                                    
                                                              
                                                
noncomputable def spokeCol (a b φ : ℝ) : Matrix (Fin 2) Unit ℂ :=
  fun i _=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase (-φ)

noncomputable def spokeRow (a b φ : ℝ) : Matrix Unit (Fin 2) ℂ :=
  fun _ i=>if i=0 then Complex.I*(a:ℂ) else Complex.I*(b:ℂ)*phase φ

noncomputable def spokePortD (d : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(1:ℂ),(1+d:ℂ)]

noncomputable def spokeCorrection (a b d φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((a^2:ℝ):ℂ),((a*b:ℝ):ℂ)*phase φ;
    star (((a*b:ℝ):ℂ)*phase φ),((b^2+d:ℝ):ℂ)]

lemma spokePortD_sub_product (a b d φ : ℝ) :
    spokePortD d-spokeCol a b φ*spokeRow a b φ=1+spokeCorrection a b d φ := by
  have hp : phase (-φ)*phase φ=1 := by
    rw [phase,phase,←Complex.exp_add]
    simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spokePortD,spokeCol,spokeRow,spokeCorrection,Matrix.diagonal_apply,
      Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply,phase_star,star_mul,
      Complex.star_def,Complex.conj_ofReal,←Complex.star_def]
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  · push_cast
    calc
      _=1+(d:ℂ)-Complex.I^2*(b:ℂ)^2*(phase (-φ)*phase φ) := by ring
      _=_ := by rw [hp,Complex.I_sq];ring

                                                                
                                                                      
end Astra2.BenzenoidSeparated

                                                  
namespace Astra2.BenzenoidSeparated
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedSamePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,(‖T 0 1‖:ℂ);(‖T 0 1‖:ℂ),T 1 1]

                                                                   
                                                                   
                                                                 
theorem align_same_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedSamePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedSamePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hψ⟩ := same_phase_exists (-(T 0 1))
  have hz : T 0 1=(‖T 0 1‖:ℂ)*phase ψ := by
    simp only [norm_neg] at hψ
    linear_combination -hψ
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedSamePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedSamePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(‖T 0 1‖:ℂ)*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(‖T 0 1‖:ℂ) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((‖T 0 1‖:ℂ)*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(‖T 0 1‖:ℂ)*(q*star q) := by
            rw [star_mul]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedSamePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedSamePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedSamePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedSamePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidSeparated

                                                    
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

                                                                   
                                                                 
theorem lace_shared_card_two {u v : Vertex} (h : lace u v) :
    (cellsOf u∩cellsOf v).card=2 := by
  obtain ⟨a,b,t⟩ := u
  cases t
  · rcases (lace_down a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,false)∩cellsOf (a,b,true)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a,b+1,true)={(a,b+1),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,false)∩cellsOf (a+1,b,true)={(a+1,b),(a+1,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
  · rcases (lace_up a b v).mp h with rfl|rfl|rfl
    · have he : cellsOf (a,b,true)∩cellsOf (a,b,false)={(a+1,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a,b-1,false)={(a,b),(a+1,b)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]
    · have he : cellsOf (a,b,true)∩cellsOf (a-1,b,false)={(a,b),(a,b+1)} := by
        ext c
        obtain ⟨x,y⟩ := c
        simp [cellsOf,Prod.mk.injEq] <;> omega
      rw [he];simp [Prod.mk.injEq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

                                                                        
                                                                         
                                                                            
def coreProtected (H : Finset Cell) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    unloadedAt W r (a,b,s) ∧ ∀ k,unloadedAt W r (terminal a b s k)

def awayFromCores (H : Finset Cell) (u : Vertex) : Prop :=
  ∀ a b s,cellsOf (a,b,s)⊆H →
    u≠(a,b,s) ∧ ∀ k,u≠terminal a b s k

                                                                 
                                                                     
def GoodLoadedBody (H : Finset Cell) : Prop :=
  ∀ (θ : Vertex → Vertex → ℝ), (∀ u v,θ v u= -θ u v) →
  ∀ (W W' : Vertex → Vertex → ℝ),
    (∀ u v,W v u=W u v) → (∀ u v,W' v u=W' u v) →
    (∀ u v,0≤W u v) → (∀ u v,W u v≤W' u v) →
  ∀ (r r' : Vertex → ℝ), (∀ u,1≤r u) → (∀ u,r u≤r' u) →
    coreProtected H W r → coreProtected H W' r' →
  ∀ t : ℝ,0<t →
    ‖(loadedShift H θ W r (Subtype.val : verts H→Vertex) t).det‖≤
    ‖(loadedShift H (fun _ _=>0) W' r' (Subtype.val : verts H→Vertex) t).det‖

lemma protected_restrict {H K : Finset Cell} (hle : K⊆H)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (hp : coreProtected H W r) :
    coreProtected K W r := by
  intro a b s h
  exact hp a b s (h.trans hle)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma core_terminal_lace (a b : ℤ) (s : Bool) (k : Fin 3) : lace (a,b,s) (terminal a b s k) := by
  cases s <;> fin_cases k <;> simp [terminal,lace_up,lace_down]

                                                                    
                                                                  
                                                                    
                                                                     
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end



section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Finset FluxCycle
open scoped BigOperators

/-- Two selected adjacent complete triangles can share their one
original dual edge, but neither shares an edge with a third full
triangle. Other full triangles may share cells with this pair and
arbitrarily many edges with one another. -/
def locallyIsolatedPair (H : Finset Cell) (u v : Vertex) : Prop :=
  ∀ w : Vertex,cellsOf w⊆H → w≠u → w≠v →
    (cellsOf u∩cellsOf w).card≤1 ∧ (cellsOf v∩cellsOf w).card≤1

lemma locallyIsolatedPair_no_other_edge (H : Finset Cell) {u v z w : Vertex}
    (hp : locallyIsolatedPair H u v) (hz : z=u∨z=v)
    (hw : cellsOf w⊆H) (hwu : w≠u) (hwv : w≠v)
    {x y : Cell} (hne : x≠y)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) : False := by
  have hc : ({x,y} : Finset Cell)⊆cellsOf z∩cellsOf w := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hxz,hyz,hxw,hyw]
  have hcard : ({x,y} : Finset Cell).card=2 := Finset.card_pair hne
  have hle := Finset.card_le_card hc
  obtain ⟨h1,h2⟩ := hp w hw hwu hwv
  rcases hz with rfl|rfl <;> omega

/-- The selected pair's original dual cycle flags. Root order:
tips 0,1 and common cells 2,3. There are two equal pairs of exposed
boundary flags, and their sum is the shared dual edge's flag. This
uses only local isolation of the chosen pair in the original finite
F₂ fill, not absence of other interior vertices. -/
theorem selected_pair_cycle_flags (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support→w∈H) :
    flag p (pairRoot a b o 0) (pairRoot a b o 2)=flag p (pairRoot a b o 0) (pairRoot a b o 3) ∧
    flag p (pairRoot a b o 1) (pairRoot a b o 2)=flag p (pairRoot a b o 1) (pairRoot a b o 3) ∧
    flag p (pairRoot a b o 2) (pairRoot a b o 3)=
      flag p (pairRoot a b o 0) (pairRoot a b o 3)+
      flag p (pairRoot a b o 1) (pairRoot a b o 3) := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  fin_cases o
  · change locallyIsolatedPair H (a,b,true) (a,b,false) at hiso
    have hn02 : ¬cellsOf (a,b-1,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : h a b=U a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a,b) (a+1,b)=U a b := by
      exact e02raw
    have hn03 : ¬cellsOf (a-1,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : v a b=U a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a,b) (a,b+1)=U a b := by
      exact e03raw
    have hn12 : ¬cellsOf (a+1,b,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : v (a+1) b=D a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a+1,b+1) (a+1,b)=D a b := by
      rw [flag_symm p (a+1,b+1) (a+1,b)]
      exact e12raw
    have hn13 : ¬cellsOf (a,b+1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : h a (b+1)=D a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a+1,b+1) (a,b+1)=D a b := by
      rw [flag_symm p (a+1,b+1) (a,b+1)]
      exact e13raw
    have e23 : flag p (a+1,b) (a,b+1)=U a b+D a b := by
      exact (eD a b).symm
    change flag p (a,b) (a+1,b)=flag p (a,b) (a,b+1) ∧
      flag p (a+1,b+1) (a+1,b)=flag p (a+1,b+1) (a,b+1) ∧
      flag p (a+1,b) (a,b+1)=flag p (a,b) (a,b+1)+flag p (a+1,b+1) (a,b+1)
    simp only [e02,e03,e12,e13,e23, and_self]
  · change locallyIsolatedPair H (a,b,true) (a,b-1,false) at hiso
    have hn02 : ¬cellsOf (a-1,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : v a b=U a b := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a,b+1) (a,b)=U a b := by
      rw [flag_symm p (a,b+1) (a,b)]
      exact e02raw
    have hn03 : ¬cellsOf (a,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : d a b=U a b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a,b+1) (a+1,b)=U a b := by
      rw [flag_symm p (a,b+1) (a+1,b)]
      exact e03raw
    have hn12 : ¬cellsOf (a,b-1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : d a (b-1)=D a (b-1) := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a+1,b-1) (a,b)=D a (b-1) := by
      simpa [d] using e12raw
    have hn13 : ¬cellsOf (a+1,b-1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a+1,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : v (a+1) (b-1)=D a (b-1) := by
      rw [←eV]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a+1,b-1) (a+1,b)=D a (b-1) := by
      simpa [v] using e13raw
    have e23 : flag p (a,b) (a+1,b)=U a b+D a (b-1) := by
      exact (eH a b).symm
    change flag p (a,b+1) (a,b)=flag p (a,b+1) (a+1,b) ∧
      flag p (a+1,b-1) (a,b)=flag p (a+1,b-1) (a+1,b) ∧
      flag p (a,b) (a+1,b)=flag p (a,b+1) (a+1,b)+flag p (a+1,b-1) (a+1,b)
    simp only [e02,e03,e12,e13,e23, and_self]
  · change locallyIsolatedPair H (a,b,true) (a-1,b,false) at hiso
    have hn02 : ¬cellsOf (a,b-1,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e02raw : h a b=U a b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn02, add_zero]
    have e02 : flag p (a+1,b) (a,b)=U a b := by
      rw [flag_symm p (a+1,b) (a,b)]
      exact e02raw
    have hn03 : ¬cellsOf (a,b,false)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inl rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e03raw : d a b=U a b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Dout _ _ hn03, add_zero]
    have e03 : flag p (a+1,b) (a,b+1)=U a b := by
      exact e03raw
    have hn12 : ¬cellsOf (a-1,b,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e12raw : d (a-1) b=D (a-1) b := by
      rw [←eD]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn12, zero_add]
    have e12 : flag p (a-1,b+1) (a,b)=D (a-1) b := by
      rw [flag_symm p (a-1,b+1) (a,b)]
      simpa [d] using e12raw
    have hn13 : ¬cellsOf (a-1,b+1,true)⊆H := by
      intro hf
      exact locallyIsolatedPair_no_other_edge H hiso (Or.inr rfl) hf (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b+1)) (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    have e13raw : h (a-1) (b+1)=D (a-1) b := by
      rw [←eH]
      try simp only [add_sub_cancel_right, sub_add_cancel]
      rw [Uout _ _ hn13, zero_add]
    have e13 : flag p (a-1,b+1) (a,b+1)=D (a-1) b := by
      simpa [h] using e13raw
    have e23 : flag p (a,b) (a,b+1)=U a b+D (a-1) b := by
      exact (eV a b).symm
    change flag p (a+1,b) (a,b)=flag p (a+1,b) (a,b+1) ∧
      flag p (a-1,b+1) (a,b)=flag p (a-1,b+1) (a,b+1) ∧
      flag p (a,b) (a,b+1)=flag p (a+1,b) (a,b+1)+flag p (a-1,b+1) (a,b+1)
    simp only [e02,e03,e12,e13,e23, and_self]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- Deleting an arbitrary set of edges supported on a collection of
root vertices preserves connectivity if their retained genuine
edges still form a connected star around a specified root. -/
theorem connected_delete_root_edges_of_star {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hstar : ∀ i : Fin n,i≠k→(G.deleteEdges E).Adj (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have reachRoot (i : Fin n) : T.Reachable (r i) (r k) := by
    by_cases h : i=k
    · subst i;exact SimpleGraph.Reachable.rfl
    · exact (hstar i h).reachable
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (reachRoot i).trans (reachRoot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p

/-- Once a whole connected region is cut along edges whose endpoints
are specified roots, every remaining component has a root. -/
theorem root_supported_cut_cover {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j) :
    ∀ x : V,∃ i : Fin n,(G.deleteEdges E).Reachable (r i) x := by
  classical
  let F := G.deleteEdges E
  have lift {x y : V} (p : G.Walk x y) :
      (∃ i : Fin n,F.Reachable (r i) x) → (∃ i : Fin n,F.Reachable (r i) y) := by
    induction p with
    | nil => exact id
    | @cons x y z h p ih =>
      rintro ⟨i,hi⟩
      by_cases hc : s(x,y)∈E
      · obtain ⟨j,l,_,rfl⟩ := hcut x y hc
        exact ih ⟨l,SimpleGraph.Reachable.rfl⟩
      · exact ih ⟨i,hi.trans (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : F.Adj x y).reachable⟩
  intro x
  obtain ⟨p⟩ := hG (r k) x
  exact lift p ⟨k,SimpleGraph.Reachable.rfl⟩

/-- All actual edges in a retained root star are bridges. Removing
them separates every distinct root, even if there are many unrelated
cycles away from the original selected cluster. -/
theorem bridge_star_cut_separates {V : Type*} {n : ℕ}
    (T : SimpleGraph V) (r : Fin n→V) (k : Fin n) (hr : Function.Injective r)
    (E : Set (Sym2 V))
    (hstar : ∀ i : Fin n,i≠k→T.Adj (r i) (r k))
    (hbridge : ∀ i : Fin n,i≠k→T.IsBridge s(r i,r k))
    (hcut : ∀ i : Fin n,i≠k→s(r i,r k)∈E) :
    ∀ i j : Fin n,i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  have hn (i : Fin n) (hi : i≠k) : ¬F.Reachable (r i) (r k) := by
    intro h
    exact (SimpleGraph.isBridge_iff.mp (hbridge i hi))
      (h.mono (T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i hi))))
  intro i j hij hp
  by_cases hi : i=k
  · subst i;exact hn j hij.symm hp.symm
  · by_cases hj : j=k
    · subst j;exact hn i hi hp
    · have hne : s(r j,r k)≠s(r i,r k) := by
        intro he
        rw [Sym2.eq_iff] at he
        rcases he with ⟨e,_⟩|⟨e,_⟩
        · exact hij.symm (hr e)
        · exact hj (hr e)
      have hd : (T.deleteEdges {s(r i,r k)}).Adj (r j) (r k) :=
        SimpleGraph.deleteEdges_adj.mpr ⟨hstar j hj,by simpa using hne⟩
      have hle : F≤T.deleteEdges {s(r i,r k)} :=
        T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i hi))
      exact (SimpleGraph.isBridge_iff.mp (hbridge i hi)) ((hp.mono hle).trans hd.reachable)

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- All four physical roots of the selected pair are occupied. -/
def selectedPairRoot (H : Finset Cell) (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (i : Fin 4) : ↑(H : Set Cell) :=
  ⟨pairRoot a b o i,by
    have hm : pairRoot a b o i∈Finset.univ.image (pairRoot a b o) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [pairRoot_image] at hm
    exact (Finset.mem_union.mp hm).elim (fun h=>hu h) (fun h=>hv h)⟩

/-- Delete just the two exposed boundary edges of one selected
edge-isolated adjacent pair, keeping its original shared root 2 as
the center of a three-edge star. The original region stays connected
and all three retained star edges are actual bridges, although the
other original complete triangles may have many cycles. -/
theorem selected_pair_boundary_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3) (hu : cellsOf (a,b,true)⊆H)
    (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) :
    let r := selectedPairRoot H a b o hu hv
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges {s(r 0,r 3),s(r 1,r 3)}
    T.Connected ∧ ∀ i : Fin 4,i≠2→T.Adj (r i) (r 2) ∧ T.IsBridge s(r i,r 2) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedPairRoot H a b o hu hv
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 3),s(r 1,r 3)}
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>pairRoot_injective a b o (congrArg Subtype.val e)
  have heSupport (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    have E' : s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 1,r 3) := by simpa [E] using h
    rcases E' with E'|E' <;> rw [Sym2.eq_iff] at E' <;>
      rcases E' with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,3,ex,ey⟩
    · exact ⟨3,0,ex,ey⟩
    · exact ⟨1,3,ex,ey⟩
    · exact ⟨3,1,ex,ey⟩
  have hstar (i : Fin 4) (hi : i≠2) : T.Adj (r i) (r 2) := by
    have hGadj : G.Adj (r i) (r 2) := (pairRoot_adj a b o i 2).mpr
      ⟨hi,by simp,by simp⟩
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨hGadj,?_⟩
    intro h
    have h' : s(r i,r 2)=s(r 0,r 3)∨s(r i,r 2)=s(r 1,r 3) := by simpa [E] using h
    rcases h' with h'|h' <;> rw [Sym2.eq_iff] at h' <;>
      rcases h' with ⟨_,e⟩|⟨_,e⟩
    · exact (hr.ne (by decide : (2:Fin 4)≠3)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠0)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠3)) e
    · exact (hr.ne (by decide : (2:Fin 4)≠1)) e
  have hconn : T.Connected := connected_delete_root_edges_of_star G hB.2.1 r 2 E heSupport hstar
  refine ⟨hconn,fun i hi=>⟨hstar i hi,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hstar i hi))).mpr
  intro u c hc he
  let φ : T →g cellGraph := ⟨Subtype.val, fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hflags := selected_pair_cycle_flags H hB a b o hu hv hiso p hp hsup
  have hmap (i j : Fin 4) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (pairRoot a b o i) (pairRoot a b o j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hn03 : flag p (pairRoot a b o 0) (pairRoot a b o 3)=0 := by
    by_contra hn
    have hc' := (hmap 0 3).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 (by simp [E])
  have hn13 : flag p (pairRoot a b o 1) (pairRoot a b o 3)=0 := by
    by_contra hn
    have hc' := (hmap 1 3).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 (by simp [E])
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  fin_cases i
  · have H := (flag_nonzero p _ _).mpr ((hmap 0 2).mp ha)
    exact H (hflags.1.trans hn03)
  · have H := (flag_nonzero p _ _).mpr ((hmap 1 2).mp ha)
    exact H (hflags.2.1.trans hn13)
  · exact hi rfl
  · have H := (flag_nonzero p _ _).mpr ((hmap 2 3).mp ha.symm)
    exact H (by rw [hflags.2.2,hn03,hn13,add_zero])

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma selected_pair_boundary_outside {H : Finset Cell} {u v z w : Vertex}
    (hp : locallyIsolatedPair H u v) (hz : z=u∨z=v)
    (hwu : w≠u) (hwv : w≠v)
    {x y : Cell} (hxH : x∈H) (hne : x≠y)
    (hxz : x∈cellsOf z) (hyz : y∈cellsOf z)
    (hxw : x∈cellsOf w) (hyw : y∈cellsOf w) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj x d := by
  have hn : ¬cellsOf w⊆H := fun hw=>locallyIsolatedPair_no_other_edge H hp hz hw hwu hwv hne hxz hyz hxw hyw
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp hn
  exact ⟨d,hout,sector_cells_adj hxw hd (fun e=>hout (e ▸ hxH))⟩

/-- Each of the four physical roots of an edge-isolated adjacent
pair has an actual exterior neighbor, by the missing third cell of
an unshared opposite elementary triangle. -/
theorem selected_pair_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (o : Fin 3) (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) (i : Fin 4) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (pairRoot a b o i) d := by
  have hmem : pairRoot a b o i∈H := (selectedPairRoot H a b o hu hv i).property
  fin_cases o
  · change locallyIsolatedPair H (a,b,true) (a,b,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inr rfl) (w:=(a+1,b,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b+1)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
  · change locallyIsolatedPair H (a,b,true) (a,b-1,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b-1) d
      exact selected_pair_boundary_outside hiso (Or.inr rfl) (w:=(a,b-1,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b-1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a-1,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a,b+1)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b+1)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
  · change locallyIsolatedPair H (a,b,true) (a-1,b,false) at hiso
    fin_cases i
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a+1,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a+1,b)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a-1,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inr rfl) (w:=(a-1,b,true))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a-1,b+1)) (y:=(a,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b-1,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
    · change ∃ d : Cell,d∉H ∧ cellGraph.Adj (a,b+1) d
      exact selected_pair_boundary_outside hiso (Or.inl rfl) (w:=(a,b,false))
        (by simp [Prod.mk.injEq] <;> omega) (by simp [Prod.mk.injEq] <;> omega)
        (x:=(a,b+1)) (y:=(a+1,b)) hmem (by simp [Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)
        (by simp [cellsOf,Prod.mk.injEq] <;> omega) (by simp [cellsOf,Prod.mk.injEq] <;> omega)

/-- In a disjoint connected-cell partition of a hole-free finite
benzenoid, if each retained part contains one true original external
neighbor root, then each part itself is hole-free. Removed cells in
any other part reach that part's outside root along its actual
connected cell graph. -/
theorem rooted_partition_hole_free_general {n : ℕ} (H : Finset Cell) (hB : IsBenzenoid H)
    (part : Fin n → Finset Cell) (r : Fin n → Cell)
    (hroot : ∀ i,r i∈part i)
    (hcover : ∀ c : Cell,c∈H↔∃ i,c∈part i)
    (hdis : ∀ i j : Fin n,i≠j→Disjoint (part i) (part j))
    (hconn : ∀ i,(cellGraph.induce (part i : Set Cell)).Connected)
    (hout : ∀ i,∃ d : Cell,d∉H ∧ cellGraph.Adj (r i) d)
    (i : Fin n) : IsBenzenoid (part i) := by
  classical
  refine ⟨⟨r i,hroot i⟩,hconn i,?_⟩
  let S := part i
  have hs : S⊆H := fun c hc=>(hcover c).mpr ⟨i,hc⟩
  let L := cellGraph.induce (S : Set Cell)ᶜ
  let K := cellGraph.induce (H : Set Cell)ᶜ
  let f : K →g L := ⟨fun u=>⟨u.val,fun hu=>u.property (hs hu)⟩,fun {_ _} h=>h⟩
  have hreach (u : ↑(S : Set Cell)ᶜ) : ∃ v : ↑(H : Set Cell)ᶜ,L.Reachable u (f v) := by
    by_cases hu : u.val∈H
    · obtain ⟨j,hj⟩ := (hcover _).mp hu
      have hji : j≠i := by intro e; subst j; exact u.property hj
      let g : (cellGraph.induce (part j : Set Cell)) →g L :=
        ⟨fun x=>⟨x.val,fun hx=>Finset.disjoint_left.mp (hdis j i hji) x.property hx⟩,fun {_ _} h=>h⟩
      let x : ↑(part j : Set Cell) := ⟨u.val,hj⟩
      let y : ↑(part j : Set Cell) := ⟨r j,hroot j⟩
      have e : g x=u := Subtype.ext rfl
      have hx : L.Reachable u (g y) := by
        have h := (hconn j x y).map g
        rwa [e] at h
      obtain ⟨d,hd,had⟩ := hout j
      let v : ↑(H : Set Cell)ᶜ := ⟨d,hd⟩
      have h : L.Adj (g y) (f v) := had
      exact ⟨v,hx.trans h.reachable⟩
    · let v : ↑(H : Set Cell)ᶜ := ⟨u.val,hu⟩
      have e : f v=u := Subtype.ext rfl
      exact ⟨v,by rw [e]⟩
  haveI := hB.2.2.nonempty.map f
  refine ⟨?_⟩
  intro u v
  obtain ⟨x,hx⟩ := hreach u
  obtain ⟨y,hy⟩ := hreach v
  exact hx.trans (((hB.2.2 x y).map f).trans hy.symm)


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Rooted original cell sectors, but without the old GraftedCells
(tree-like sector) assertion. When other complete triangles lie
inside the sectors that stronger old assertion would be false. -/
structure RootedSectorPartitionAny {ι : Type*} (root : ι→Cell) (H : Finset Cell) where
  part : ι→Finset Cell
  root_mem : ∀ i,root i∈part i
  cover : ∀ c,c∈H↔∃ i,c∈part i
  disj : ∀ i j,i≠j→Disjoint (part i) (part j)
  cross : ∀ i j,i≠j→∀ u∈part i,∀ v∈part j,
    cellGraph.Adj u v → u=root i∧v=root j

/-- Remove only the five physical dual edges of a locally edge-isolated
complete adjacent pair. The four original roots separate into four
disjoint nonempty connected, hole-free, strictly smaller sectors.
Other full triangles are allowed to share original cells with the
selected pair and arbitrary edges with one another. -/
theorem selected_pair_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (o : Fin 3)
    (hu : cellsOf (a,b,true)⊆H) (hv : cellsOf (pairLower a b o)⊆H)
    (hiso : locallyIsolatedPair H (a,b,true) (pairLower a b o)) :
    ∃ p : RootedSectorPartitionAny (pairRoot a b o) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedPairRoot H a b o hu hv
  have hr : Function.Injective r := fun _ _ e=>pairRoot_injective a b o (congrArg Subtype.val e)
  let E : Set (Sym2 ↑(H : Set Cell)) := {s(r 0,r 3),s(r 1,r 3)}
  let T := G.deleteEdges E
  let E' : Set (Sym2 ↑(H : Set Cell)) := {e | ∃ i : Fin 4,i≠2∧e=s(r i,r 2)}
  let F := T.deleteEdges E'
  have hdata := selected_pair_boundary_deleted_bridges H hB a b o hu hv hiso
  change T.Connected ∧ ∀ i : Fin 4,i≠2→T.Adj (r i) (r 2) ∧ T.IsBridge s(r i,r 2) at hdata
  obtain ⟨hconnT,hstar⟩ := hdata
  have hsSupp (x y : ↑(H : Set Cell)) (h : s(x,y)∈E') :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    obtain ⟨i,hi,e⟩ := h
    rw [Sym2.eq_iff] at e
    rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨i,2,ex,ey⟩
    · exact ⟨2,i,ex,ey⟩
  have hE (x y : ↑(H : Set Cell)) (h : s(x,y)∈E) :
      ∃ i j : Fin 4,x=r i∧y=r j := by
    have e : s(x,y)=s(r 0,r 3)∨s(x,y)=s(r 1,r 3) := by simpa [E] using h
    rcases e with e|e <;> rw [Sym2.eq_iff] at e <;>
      rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
    · exact ⟨0,3,ex,ey⟩
    · exact ⟨3,0,ex,ey⟩
    · exact ⟨1,3,ex,ey⟩
    · exact ⟨3,1,ex,ey⟩
  have hsep := bridge_star_cut_separates T r 2 hr E'
    (fun i hi=>(hstar i hi).1) (fun i hi=>(hstar i hi).2) (fun i hi=>⟨i,hi,rfl⟩)
  have hcover := root_supported_cut_cover T hconnT r 2 E' hsSupp
  let part : Fin 4→Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 4) : pairRoot a b o i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 4) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 4) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 4,c=pairRoot a b o l) : c=pairRoot a b o k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 4) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=pairRoot a b o i ∧ v=pairRoot a b o j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 4,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : RootedSectorPartitionAny (pairRoot a b o) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F≤G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 4) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  have hout (i : Fin 4) := selected_pair_root_outside_neighbor H a b o hu hv hiso i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free_general H hB part (pairRoot a b o) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : pairRoot a b o j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end









section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

/-- The diagonal colour signature turns the Hermitian adjoint of a
bipartite imaginary shift back into itself. Its inverse is therefore
Hermitian within a colour, and skew-Hermitian across the two colours. -/
theorem inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (color : ι → Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ) (i j : ι) :
    let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
    star (D⁻¹ j i) = if color i=color j then D⁻¹ i j else -D⁻¹ i j := by
  classical
  let D : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • A
  let eps (i : ι) : ℂ := if color i then 1 else -1
  let J := Matrix.diagonal eps
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr
    (ne_of_gt (bipartite_det_positive A color false hA hz t))
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hJJ : J*J=1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [J,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
      cases he : color i <;> simp [eps,he]
    · simp [J,Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  have hform : Dᴴ=J*D*J := by
    ext i j
    simp only [D,J,Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hA.eq,Matrix.add_apply,Matrix.smul_apply,
      Matrix.diagonal_mul,Matrix.mul_diagonal]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI]
    by_cases h : color i=color j
    · rw [hz i j h]
      by_cases hij : i=j
      · subst j; cases he : color i <;> simp [eps,he,Matrix.one_apply]
      · simp [Matrix.one_apply,hij]
    · have hne : i≠j := fun e=>h (congrArg color e)
      rw [Matrix.one_apply_ne hne]
      cases hi : color i <;> cases hj : color j <;> simp_all [eps]
      all_goals ring
  have hDinv := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hDinv,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  have H := congrArg (fun M : Matrix ι ι ℂ => M i j) hInv
  rw [← Matrix.conjTranspose_nonsing_inv] at H
  simp only [Matrix.conjTranspose_apply,J,Matrix.diagonal_mul,Matrix.mul_diagonal] at H
  change star (D⁻¹ j i)=_
  rw [H]
  cases hi : color i <;> cases hj : color j <;> simp [eps,hi,hj] <;> ring

end Astra2.BenzenoidTwoAdjacent
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

lemma weighted_inverse_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    (weightedShift A r t)⁻¹ i j =
      ((r i)⁻¹:ℝ)*((1+(Complex.I*(t:ℂ)) • fluxNormalize A r)⁻¹ i j)*((r j)⁻¹:ℝ) := by
  rw [weightedShift_inverse A r hr color s hA hz t]
  simp [fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]

lemma weighted_inverse_colour_parity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    star ((weightedShift A r t)⁻¹ j i)=
      if color i=color j then (weightedShift A r t)⁻¹ i j else -((weightedShift A r t)⁻¹ i j) := by
  have H := inverse_colour_parity (fluxNormalize A r) color
    (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t i j
  dsimp only at H
  rw [weighted_inverse_entry A r hr color s hA hz t j i,
    weighted_inverse_entry A r hr color s hA hz t i j]
  have hi : star (((r i)⁻¹:ℝ):ℂ)=(((r i)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  have hj : star (((r j)⁻¹:ℝ):ℂ)=(((r j)⁻¹:ℝ):ℂ) := by simp [Complex.star_def]
  simp only [star_mul,hi,hj,H]
  split_ifs <;> ring

lemma weighted_inverse_diagonal_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,0<r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i : ι) :
    0≤(weightedShift A r t)⁻¹ i i := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  have H := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i i
  have Hr : 0≤(N⁻¹ i i).re := (sq_nonneg _).trans H.1
  have H' := inverse_colour_parity M color hM hM0 t i i
  change star (N⁻¹ i i)=if color i=color i then N⁻¹ i i else -(N⁻¹ i i) at H'
  rw [if_pos rfl] at H'
  have Hi := congrArg Complex.im H'
  simp only [Complex.star_def,Complex.conj_im] at Hi
  have hnon : 0≤N⁻¹ i i := RCLike.nonneg_iff.mpr ⟨Hr,by change (N⁻¹ i i).im=0; linarith only [Hi]⟩
  have hrinv : 0≤(((r i)⁻¹:ℝ):ℂ) := by exact_mod_cast inv_nonneg.mpr (hr i).le
  rw [weighted_inverse_entry A r hr color s hA hz t i i]
  exact mul_nonneg (mul_nonneg hrinv hnon) hrinv


end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- An added real diagonal load of at least one preserves both
opposite-colour resolvent entry contraction inequalities. This follows
by normalization to the unit diagonal and contraction at both physical
coordinates, not by assuming the weighted inverse is unit-diagonal. -/
theorem weighted_cross_inverse_entry_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ i i).re ∧
      ‖(weightedShift A r t)⁻¹ i j‖^2≤((weightedShift A r t)⁻¹ j j).re := by
  let M := fluxNormalize A r
  let N : Matrix ι ι ℂ := 1+(Complex.I*(t:ℂ)) • M
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hM : M.IsHermitian := fluxNormalize_hermitian A r hA
  have hM0 : ∀ i j,color i=color j→M i j=0 := fluxNormalize_same_color A r color hz
  have hN : 0<N.det := bipartite_det_positive M color s hM hM0 t
  have hreal : N+Nᴴ=1+1 := by
    unfold N
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul,hM.eq]
    have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
      simp [Complex.star_def,Complex.conj_I]
    rw [hI,neg_smul]
    abel
  obtain ⟨h0,h1⟩ := cross_inverse_entry_bounds N (isUnit_iff_ne_zero.mpr (ne_of_gt hN)) hreal i j
  have hinv (u : ι) : 0≤(r u)⁻¹ ∧ (r u)⁻¹≤1 :=
    ⟨inv_nonneg.mpr (hrp u).le,(inv_le_one₀ (hrp u)).mpr (hr u)⟩
  have H (u v : ι) : (weightedShift A r t)⁻¹ u v=
      (((r u)⁻¹:ℝ):ℂ)*N⁻¹ u v*(((r v)⁻¹:ℝ):ℂ) :=
    weighted_inverse_entry A r hrp color s hA hz t u v
  have Hnorm : ‖(weightedShift A r t)⁻¹ i j‖^2=
      (r i)⁻¹^2*(r j)⁻¹^2*‖N⁻¹ i j‖^2 := by
    rw [H,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hinv i).1,abs_of_nonneg (hinv j).1]
    ring
  have Hdiag (u : ι) : ((weightedShift A r t)⁻¹ u u).re=(r u)⁻¹^2*(N⁻¹ u u).re := by
    rw [H]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
      sub_zero,zero_add,add_zero]
    ring
  have hsqle (u : ι) : (r u)⁻¹^2≤1 := by
    have H := pow_le_pow_left₀ (hinv u).1 (hinv u).2 2
    simpa using H
  rw [Hnorm,Hdiag,Hdiag]
  constructor
  · have H := mul_le_mul_of_nonneg_right (hsqle j) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r i)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h0 (sq_nonneg (r i)⁻¹)
    calc
      _=(r i)⁻¹^2*((r j)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r i)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''
  · have H := mul_le_mul_of_nonneg_right (hsqle i) (sq_nonneg ‖N⁻¹ i j‖)
    have H' := mul_le_mul_of_nonneg_left (H.trans_eq (one_mul _)) (sq_nonneg (r j)⁻¹)
    have H'' := mul_le_mul_of_nonneg_left h1 (sq_nonneg (r j)⁻¹)
    calc
      _=(r j)⁻¹^2*((r i)⁻¹^2*‖N⁻¹ i j‖^2) := by ring
      _≤(r j)⁻¹^2*‖N⁻¹ i j‖^2 := H'
      _≤_ := H''

/-- The actual weighted opposite-colour effective sector retains the
same quantitative cone as the original unweighted diamond sector,
provided its physical interface edges remain unit-weighted. -/
theorem weighted_cross_sector_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1≤r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1)
    (hc : color (e 0)≠color (e 1)) :
    let D := weightedShift A r t
    let S := effectiveSector e z D t
    (∀ i,0≤S i i) ∧ star (S 1 0)= -S 0 1 ∧ CrossValid (t^2) (dataOf D.det.re S) := by
  classical
  dsimp only
  let D := weightedShift A r t
  let R : Matrix (Fin 2) (Fin 2) ℂ := D⁻¹.submatrix e e
  have hrp (u : ι) : 0<r u := zero_lt_one.trans_le (hr u)
  have hD : 0<D.det := weightedShift_det_positive A r hrp color s hA hz t
  have he : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  have hDiag (i : Fin 2) : 0≤R i i :=
    weighted_inverse_diagonal_nonneg A r hrp color s hA hz t _
  have hx : star (R 1 0)= -R 0 1 := by
    have H := weighted_inverse_colour_parity A r hrp color s hA hz t (e 0) (e 1)
    simpa [R,D,hc] using H
  have hdpos : 0<D.det.re := (RCLike.pos_iff.mp hD).1
  have hSdiag (i : Fin 2) : 0≤gramSector R z (t^2) i i := by
    rw [gramSector_diag R z (t^2) hm]
    exact mul_nonneg (by exact_mod_cast sq_nonneg t) (hDiag i)
  have hSkew : star (gramSector R z (t^2) 1 0) = -gramSector R z (t^2) 0 1 := by
    unfold gramSector
    simp only [star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_conj]
    have H : (starRingEnd ℂ) (R 1 0) = -R 0 1 := hx
    rw [H]
    ring
  obtain ⟨hA,hB⟩ := weighted_cross_inverse_entry_bounds A r hr color s hA hz t (e 0) (e 1)
  rw [he]
  refine ⟨hSdiag,hSkew,hdpos,(RCLike.nonneg_iff.mp (hSdiag 0)).1,
    (RCLike.nonneg_iff.mp (hSdiag 1)).1,norm_nonneg _,?_,?_⟩
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 0 0).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 0 0).re := hA
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]
  · change ‖gramSector R z (t^2) 0 1‖^2≤t^2*(gramSector R z (t^2) 1 1).re
    rw [gramSector_norm R z _ (sq_nonneg t) hm,gramSector_diag R z _ hm]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    have H : ‖R 0 1‖^2≤(R 1 1).re := hB
    nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg (t^2))]

end Astra2.BenzenoidOneInterior
end







section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def centerPairMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1,Complex.I*(t:ℂ);Complex.I*(t:ℂ),1]

noncomputable def centerPairInverse (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/((1+t^2:ℝ):ℂ)) • (!![1,-Complex.I*(t:ℂ);-Complex.I*(t:ℂ),1] :
    Matrix (Fin 2) (Fin 2) ℂ)

theorem centerPair_det (t : ℝ) : (centerPairMatrix t).det = ((1+t^2:ℝ):ℂ) := by
  simp [centerPairMatrix,Matrix.det_fin_two]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem centerPair_inv (t : ℝ) : (centerPairMatrix t)⁻¹=centerPairInverse t := by
  have H : (centerPairMatrix t)*(centerPairInverse t)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [centerPairMatrix,centerPairInverse,Matrix.mul_apply,
      Matrix.smul_apply,Matrix.one_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(t:ℂ)^2)≠0 by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq] <;> ring
  have hd : IsUnit (centerPairMatrix t).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+t^2:ℝ)≠0 by positivity))
  calc
    _ = (centerPairMatrix t)⁻¹*1 := by simp
    _ = (centerPairMatrix t)⁻¹*((centerPairMatrix t)*(centerPairInverse t)) := by rw [H]
    _ = _ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


















section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
theorem loadedShift_pairGauge_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex → ℝ) (w : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (g : Vertex → ℝ) (f : ι → Vertex) (t : ℝ) :
    (loadedShift H (pairGauge θ g) w r f t).det=(loadedShift H θ w r f t).det := by
  classical
  let d : ι → ℂ := fun i=>Complex.exp (Complex.I*(g (f i):ℂ))
  have hd (i : ι) : d i≠0 := Complex.exp_ne_zero _
  have he : loadedShift H (pairGauge θ g) w r f t =
      Matrix.diagonal (fun i=>(d i)⁻¹)*loadedShift H θ w r f t*Matrix.diagonal d := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      calc
        _ = ((d i)⁻¹*d i)*((r (f i))^2:ℝ) := by rw [inv_mul_cancel₀ (hd i),one_mul]
        _ = _ := by ring
    · by_cases hr : IsEdge H (f i) (f j)
      · simp [WeightedDet.weightedPhaseMatrix,h,hr,pairGauge_phase,d]
        ring
      · simp [WeightedDet.weightedPhaseMatrix,h,hr]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  rw [show (∏ i,(d i)⁻¹)*(loadedShift H θ w r f t).det*(∏ i,d i)=
      (∏ i,(d i)⁻¹)*(∏ i,d i)*(loadedShift H θ w r f t).det by ring,
    ←Finset.prod_mul_distrib]
  simp [hd]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder

def SameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=-(d.b:ℂ)*phase φ ∧ S 1 0=-(d.b:ℂ)*phase (-φ)

def CrossShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1= -Complex.I*(d.b:ℂ)*phase φ ∧ S 1 0= -Complex.I*(d.b:ℂ)*phase (-φ)

lemma same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ, SameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0= -(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _ = star (-(‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _ = _ := by
      rw [star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_ofReal]
      ring


lemma same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hzero : S 0 1≤0) : SameShape S (dataOf D S) 0 := by
  have H := neg_nonneg.mpr hzero
  have H0 : -S 0 1=(‖S 0 1‖:ℂ) := by
    rw [real_of_complex_nonneg _ H,←complex_norm_eq_re_of_nonneg _ H,norm_neg]
  have hφ : S 0 1= -(‖S 0 1‖:ℂ) := by linear_combination -H0
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using hφ
  · rw [← hS.isHermitian.apply 1 0,hφ,star_neg]
    simp [dataOf,phase_zero,Complex.star_def,Complex.conj_ofReal]

lemma cross_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1) :
    ∃ φ, CrossShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := cross_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),hφ,?_⟩
  change S 1 0= -Complex.I*(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _ = star (star (S 1 0)) := by simp
    _ = star (-S 0 1) := congrArg star hskew
    _ = star (-(-Complex.I*(‖S 0 1‖:ℂ)*phase φ)) := congrArg (fun q : ℂ=> star (-q)) hφ
    _ = _ := by
      rw [star_neg,star_mul,star_mul,star_neg,phase_star]
      simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
      ring


lemma cross_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0≤S i i) (hskew : star (S 1 0)= -S 0 1)
    (hzero : ∃ f : ℝ,0≤f ∧ S 0 1= -Complex.I*(f:ℂ)) :
    CrossShape S (dataOf D S) 0 := by
  obtain ⟨f,hf,he⟩ := hzero
  have hn : ‖S 0 1‖=f := by
    rw [he,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg hf]
  refine ⟨real_of_complex_nonneg _ (hdiag 0),
    real_of_complex_nonneg _ (hdiag 1),?_,?_⟩
  · simpa [dataOf,phase_zero,hn] using he
  · change S 1 0 = -Complex.I*(‖S 0 1‖:ℂ)*phase (-0)
    calc
      _ = star (star (S 1 0)) := by simp
      _ = star (-S 0 1) := congrArg star hskew
      _ = star (-(-Complex.I*(f:ℂ))) := congrArg (fun q : ℂ=>star (-q)) he
      _ = _ := by
        rw [hn,neg_zero,phase_zero,star_neg,star_mul,star_neg]
        simp only [Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
        ring


end Astra2.BenzenoidTwoAdjacent
end









section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

lemma rootAny_sector_core_mem_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i : ι) : core i∈p.part i :=
  p.root_mem i


theorem rootAny_sector_vertex_shared_cell_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u : Vertex) (hu : u∈verts (p.part j))
    (c : Cell) (hc : c∈p.part i) (hcu : c∈cellsOf u) :
    c=core i := by
  obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hu
  have hcd : c≠d := by
    intro e
    exact Finset.disjoint_left.mp (p.disj i j hne) hc (e.symm ▸ hd)
  exact (p.cross i j hne c hc d hd (sector_cells_adj hcu hdu hcd)).1


theorem rootAny_sector_vertices_inter_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j) :
    verts (p.part i)∩verts (p.part j)=corners (core i)∩corners (core j) := by
  ext u
  simp only [Finset.mem_inter,corner_iff]
  constructor
  · intro ⟨hi,hj⟩
    obtain ⟨c,hc,hcu⟩ := (vert_iff _ _).mp hi
    obtain ⟨d,hd,hdu⟩ := (vert_iff _ _).mp hj
    have e1 := rootAny_sector_vertex_shared_cell_general p i j hne u hj c hc hcu
    have e2 := rootAny_sector_vertex_shared_cell_general p j i hne.symm u hi d hd hdu
    exact ⟨e1 ▸ hcu,e2 ▸ hdu⟩
  · rintro ⟨hi,hj⟩
    exact ⟨(vert_iff _ _).mpr ⟨core i,rootAny_sector_core_mem_general p i,hi⟩,
      (vert_iff _ _).mpr ⟨core j,rootAny_sector_core_mem_general p j,hj⟩⟩

                                                                         
                                                  

theorem rootAny_sector_shared_vertex_edge_iff_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (i j : ι) (hne : i≠j)
    (u v : Vertex) (hu : u∈verts (p.part j)) :
    IsEdge (p.part i) u v ↔ IsEdge {core i} u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    have e := rootAny_sector_vertex_shared_cell_general p i j hne u hu c hci (Finset.mem_inter.mp hc).1
    exact ⟨h₁,h₂,⟨c,hc,Finset.mem_singleton.mpr e⟩⟩
  · rintro ⟨h₁,h₂,⟨c,hc,hci⟩⟩
    rw [Finset.mem_singleton.mp hci] at hc
    exact ⟨h₁,h₂,⟨core i,hc,rootAny_sector_core_mem_general p i⟩⟩


theorem rootAny_sector_edge_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u v : Vertex) :
    IsEdge H u v ↔ ∃ i, IsEdge (p.part i) u v := by
  constructor
  · rintro ⟨h₁,h₂,⟨c,hc,hH⟩⟩
    obtain ⟨i,hi⟩ := (p.cover c).mp hH
    exact ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
  · rintro ⟨i,h₁,h₂,⟨c,hc,hi⟩⟩
    exact ⟨h₁,h₂,⟨c,hc,(p.cover c).mpr ⟨i,hi⟩⟩⟩


theorem rootAny_sector_vertex_cover_general {ι : Type*} {core : ι → Cell} {H : Finset Cell}
    (p : RootedSectorPartitionAny core H) (u : Vertex) :
    u∈verts H ↔ ∃ i, u∈verts (p.part i) := by
  constructor
  · intro h
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp h
    obtain ⟨i,hi⟩ := (p.cover c).mp hc
    exact ⟨i,(vert_iff _ _).mpr ⟨c,hi,hu⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc,hu⟩ := (vert_iff _ _).mp hi
    exact (vert_iff _ _).mpr ⟨c,(p.cover c).mpr ⟨i,hc⟩,hu⟩



end Astra2.BenzenoidOneInterior.Geometry.FluxHex

                                                                                                                             

                                                                                                    
end




section

/- Exact source component BenzenoidSafeFiniteVertexLoadV1 ce8251a0bdf81adb49f0023fa682142612593f06 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Independently replace the weights or phase of edges whose two
endpoints are in the specified finite protected-safe vertex set. -/
noncomputable def replaceSafePair (U : Finset Vertex) (A B : Vertex→Vertex→ℝ) :
    Vertex→Vertex→ℝ := fun u v=>if u∈U∧v∈U then B u v else A u v

noncomputable def replaceSafeDiagonal (U : Finset Vertex) (r s : Vertex→ℝ) :
    Vertex→ℝ := fun u=>if u∈U then s u else r u

lemma replaceSafePair_symm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u=A u v) (hB : ∀ u v,B v u=B u v) :
    ∀ u v,replaceSafePair U A B v u=replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_antisymm (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A v u= -A u v) (hB : ∀ u v,B v u= -B u v) :
    ∀ u v,replaceSafePair U A B v u= -replaceSafePair U A B u v := by
  intro u v
  by_cases hu : u∈U <;> by_cases hv : v∈U <;>
    simp only [replaceSafePair,hu,hv,and_true,and_false,false_and,if_true,if_false] <;>
    first | exact hB u v | exact hA u v

lemma replaceSafePair_nonneg (U : Finset Vertex) (A B : Vertex→Vertex→ℝ)
    (hA : ∀ u v,0 ≤ A u v) (hB : ∀ u v,0 ≤ B u v) :
    ∀ u v,0 ≤ replaceSafePair U A B u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafePair_mono (U : Finset Vertex) (A A' B B' : Vertex→Vertex→ℝ)
    (hA : ∀ u v,A u v ≤ A' u v) (hB : ∀ u v,B u v ≤ B' u v) :
    ∀ u v,replaceSafePair U A B u v ≤ replaceSafePair U A' B' u v := by
  intro u v
  unfold replaceSafePair
  split_ifs
  · exact hB u v
  · exact hA u v

lemma replaceSafeDiagonal_mono (U : Finset Vertex) (r r' s s' : Vertex→ℝ)
    (hr : ∀ u,r u ≤ r' u) (hs : ∀ u,s u ≤ s' u) :
    ∀ u,replaceSafeDiagonal U r s u ≤ replaceSafeDiagonal U r' s' u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

lemma replaceSafeDiagonal_ge_one (U : Finset Vertex) (r s : Vertex→ℝ)
    (hr : ∀ u,1 ≤ r u) (hs : ∀ u,1 ≤ s u) :
    ∀ u,1 ≤ replaceSafeDiagonal U r s u := by
  intro u
  unfold replaceSafeDiagonal
  split_ifs
  · exact hs u
  · exact hr u

/-- All protected rows outside the selected safe set are unchanged.
This is the actual strong weighted-body hypothesis, not a merely
formal assertion of diagonal safety. -/
theorem replaceSafe_coreProtected {H : Finset Cell}
    (U : Finset Vertex) (hU : ∀ u∈U,awayFromCores H u)
    (W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (hp : coreProtected H W r) :
    coreProtected H (replaceSafePair U W W') (replaceSafeDiagonal U r r') := by
  intro a b s h
  obtain ⟨hc,hm⟩ := hp a b s h
  have ha : (a,b,s)∉U := fun hmem=>(hU _ hmem a b s h).1 rfl
  have hb (j : Fin 3) : terminal a b s j∉U := fun hmem=>(hU _ hmem a b s h).2 j rfl
  refine ⟨?_,fun j=>?_⟩
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,ha] using hc
  · simpa [unloadedAt,replaceSafePair,replaceSafeDiagonal,hb j] using hm j

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

/- Exact source component BenzenoidSafeLoadedShiftEntriesV1 aff28f78236a0820dd8c9ff684e1678c4f2e9725 -/

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- A safe finite vertex modification never alters any physical
matrix entry having at least one endpoint outside the modified set.
This includes the diagonal exactly when that physical vertex is
outside the set. -/
theorem loadedShift_safe_replace_outside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (h : f i∉U∨f j∉U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H θ W r f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j
  · subst j
    have hu : f i∉U := h.elim id id
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,hu]
  · have hh : ¬(f i∈U∧f j∈U) := by
      intro q
      rcases h with h|h
      · exact h q.1
      · exact h q.2
    simp [WeightedDet.weightedPhaseMatrix,replaceSafePair,phaseZ,hh,e]

/-- On the selected finite physical block both entries instead
use the specified external weights, phases and diagonal loads. -/
theorem loadedShift_safe_replace_inside {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (U : Finset Vertex) (f : ι→Vertex) (i j : ι)
    (hi : f i∈U) (hj : f j∈U)
    (θ φ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ) :
    loadedShift H (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') f t i j =
      loadedShift H φ W' r' f t i j := by
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  by_cases e : i=j <;>
    simp [WeightedDet.weightedPhaseMatrix,replaceSafeDiagonal,replaceSafePair,phaseZ,hi,hj,e]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior

/-- All complex physical off-diagonal entries can be represented by
positive real amplitudes and a phase of an imaginary adjacency. -/
lemma positive_imaginary_phase_exists (z : ℂ) :
    ∃ φ : ℝ,z=Complex.I*(‖z‖:ℂ)*Complex.exp (Complex.I*(φ:ℂ)) := by
  let w := -Complex.I*z
  refine ⟨Complex.arg w,?_⟩
  have H := Complex.norm_mul_exp_arg_mul_I w
  have hn : ‖w‖=‖z‖ := by simp [w,norm_mul]
  rw [hn,mul_comm (Complex.arg w : ℂ) Complex.I] at H
  calc
    z = Complex.I*w := by
      change z=Complex.I*(-Complex.I*z)
      rw [show Complex.I*(-Complex.I*z)= -(Complex.I^2)*z by ring,Complex.I_sq] <;> ring
    _ = Complex.I*((‖z‖:ℂ)*Complex.exp (Complex.I*(Complex.arg w:ℂ))) :=
      congrArg (fun q : ℂ=>Complex.I*q) H.symm
    _ = _ := by ring

/-- The diagonal-independent antisymmetric phase choice for every
off-diagonal entry of a skew-Hermitian physical matrix. Assigning
each unordered pair only once bypasses any fixed lattice orientation
or separate treatment of the three possible core-pair coordinates. -/
theorem skew_physical_matrix_phase_fields {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j)) :
    ∃ θ : ι→ι→ℝ, (∀ i j,θ j i= -θ i j) ∧
      ∀ i j,i≠j→M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(θ i j:ℂ)) := by
  classical
  let α : ι→ι→ℝ := fun i j=>Classical.choose (positive_imaginary_phase_exists (M i j))
  have hα (i j : ι) : M i j=Complex.I*(‖M i j‖:ℂ)*Complex.exp (Complex.I*(α i j:ℂ)) :=
    Classical.choose_spec (positive_imaginary_phase_exists (M i j))
  let e := Fintype.equivFin ι
  let θ : ι→ι→ℝ := fun i j=>if e i<e j then α i j else if e j<e i then -α j i else 0
  refine ⟨θ,?_,?_⟩
  · intro i j
    rcases lt_trichotomy (e i) (e j) with h|h|h
    · simp [θ,h,not_lt_of_ge h.le]
    · have he : i=j := e.injective h
      subst j
      simp [θ]
    · simp [θ,h,not_lt_of_ge h.le]
  · intro i j hne
    rcases lt_or_gt_of_ne (show e i≠e j from fun h=>hne (e.injective h)) with h|h
    · simpa [θ,h] using hα i j
    · have hnorm : ‖M i j‖=‖M j i‖ := by
        rw [hskew j i hne.symm]
        simp
      have hstar : star (Complex.exp (Complex.I*(α j i:ℂ))) =
          Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
        rw [Complex.star_def,←Complex.exp_conj]
        congr 1
        simp [Complex.conj_I] <;> ring
      calc
        M i j = -star (M j i) := hskew j i hne.symm
        _ = -star (Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*(α j i:ℂ))) :=
          congrArg (fun z : ℂ=> -star z) (hα j i)
        _ = Complex.I*(‖M j i‖:ℂ)*Complex.exp (Complex.I*((-α j i:ℝ):ℂ)) := by
          simp only [star_mul,hstar,Complex.star_def,Complex.conj_I,Complex.conj_ofReal]
          ring
        _ = _ := by rw [←hnorm,show θ i j= -α j i by simp [θ,h,not_lt_of_ge h.le]]

end Astra2.BenzenoidOneInterior
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix

                                                               
                                                                     
noncomputable def phaseFreeRetainedMatrix {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j=>if i=j then M i j else Complex.I*(‖M i j‖:ℂ)

noncomputable def imaginaryAmplitudeMatrix {ι κ : Type*}
    (B : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  fun i j=>Complex.I*(‖B i j‖:ℂ)

theorem phaseFreeRetained_submatrix_equiv {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (e : ι≃κ) (M : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (M.submatrix e e)=(phaseFreeRetainedMatrix M).submatrix e e := by
  ext i j
  simp [phaseFreeRetainedMatrix,Matrix.submatrix_apply,e.injective.eq_iff]

theorem phaseFreeRetained_fromBlocks {ι κ : Type*}
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ)
    (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    phaseFreeRetainedMatrix (Matrix.fromBlocks A B C D)=
      Matrix.fromBlocks (phaseFreeRetainedMatrix A) (imaginaryAmplitudeMatrix B)
        (imaginaryAmplitudeMatrix C) (phaseFreeRetainedMatrix D) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [phaseFreeRetainedMatrix,imaginaryAmplitudeMatrix]

theorem phaseFreeRetained_diagonal {ι : Type*} [DecidableEq ι] (d : ι→ℂ) :
    phaseFreeRetainedMatrix (Matrix.diagonal d)=Matrix.diagonal d := by
  ext i j
  by_cases h : i=j <;> simp [phaseFreeRetainedMatrix,Matrix.diagonal_apply,h]

                                                                    
                                                               
                                                                    
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- An arbitrary finite physical retained matrix with real positive
diagonal, skew-Hermitian off-diagonal entries and actual lattice edge
support can be encoded in one set of nonnegative symmetric real edge
weights, positive diagonal masses, and an antisymmetric real phase.
The zero-phase matrix with the same weights and masses is exactly
the positive-imaginary-amplitude matrix. Thus realizations of the
two- and three-spoke comparison loads use a single generic operator,
not separately guessed lattice orientations. -/
theorem physical_retained_matrix_realization {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Finset Cell) (f : ι→Vertex) (hf : Function.Injective f)
    (M : Matrix ι ι ℂ) (hdiag : ∀ i,1≤(M i i).re ∧ (M i i).im=0)
    (hskew : ∀ i j,i≠j→M j i= -star (M i j))
    (hzero : ∀ i j,i≠j→¬IsEdge H (f i) (f j)→M i j=0)
    (t : ℝ) (ht : 0<t) :
    ∃ θ W r, (∀ u v,θ v u= -θ u v) ∧ (∀ u v,W v u=W u v) ∧
      (∀ u v,0≤W u v) ∧ (∀ u,1≤r u) ∧
      loadedShift H θ W r f t=M ∧
      loadedShift H (fun _ _=>0) W r f t=phaseFreeRetainedMatrix M := by
  classical
  obtain ⟨φ,hφ,hrepr⟩ := skew_physical_matrix_phase_fields M hskew
  let g : Vertex→ι := Function.invFun f
  have hg (i : ι) : g (f i)=i := Function.leftInverse_invFun hf i
  let θ : Vertex→Vertex→ℝ := fun u v=>φ (g u) (g v)
  let W : Vertex→Vertex→ℝ := fun u v=>‖M (g u) (g v)‖/t
  let r : Vertex→ℝ := fun u=>Real.sqrt (M (g u) (g u)).re
  have hnorm (i j : ι) : ‖M j i‖=‖M i j‖ := by
    by_cases h : i=j
    · subst j; rfl
    · rw [hskew i j h]
      simp
  have hd (i : ι) : ((r (f i))^2:ℝ)=(M i i).re := by
    simp only [r,hg]
    exact Real.sq_sqrt (zero_le_one.trans (hdiag i).1)
  have hc (i : ι) : (((r (f i))^2:ℝ):ℂ)=M i i := by
    apply Complex.ext
    · simpa only [Complex.ofReal_re] using hd i
    · exact (Complex.ofReal_im ((r (f i))^2)).trans (hdiag i).2.symm
  have hw (i j : ι) : t*W (f i) (f j)=‖M i j‖ := by
    simp only [W,hg]
    field_simp [ht.ne']
  have hp (i j : ι) :
      phaseZ θ (f i) (f j)=Complex.exp (Complex.I*(φ i j:ℂ)) := by
    simp [phaseZ,θ,hg]
  refine ⟨θ,W,r,fun u v=>hφ (g u) (g v),fun u v=>?_,
    fun u v=>div_nonneg (norm_nonneg _) ht.le,
    fun u=>Real.one_le_sqrt.mpr (hdiag (g u)).1,?_,?_⟩
  · dsimp [W]
    rw [hnorm (g u) (g v)]
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_pos he]
        rw [hw,hp]
        exact (hrepr i j h).symm
      · simp only [WeightedDet.weightedPhaseMatrix,if_neg h,if_neg he]
        exact (hzero i j h he).symm
  · rw [loadedShift_as_weighted]
    ext i j
    by_cases h : i=j
    · subst j
      simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_true]
      exact hc i
    · by_cases he : IsEdge H (f i) (f j)
      · simp only [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,if_neg h,if_pos he]
        rw [hw,phaseZ_zero,mul_one]
      · simp [WeightedDet.weightedPhaseMatrix,phaseFreeRetainedMatrix,h,he,hzero i j h he]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- The selected physical center and the two same-colour ports.
The real weights already incorporate the common positive t. -/
noncomputable def pairStarRetainedMatrix (a b d φ : ℝ) :
    Matrix (Fin 2 ⊕ Unit) (Fin 2 ⊕ Unit) ℂ :=
  Matrix.fromBlocks (spokePortD d) (spokeCol a b φ) (spokeRow a b φ) 1

theorem pairStarRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (a b d φ : ℝ) :
    (pairStarRetainedMatrix a b d φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
        (0 : Matrix Unit (Fin 2) ℂ) 0).det =
      (1+S+spokeCorrection a b d φ).det := by
  rw [pairStarRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks_one₂₂]
  congr 1
  calc
    spokePortD d+S-spokeCol a b φ*spokeRow a b φ =
      (spokePortD d-spokeCol a b φ*spokeRow a b φ)+S := by abel
    _ = _ := by rw [spokePortD_sub_product]; abel

theorem pairStarRetained_phaseFree (a b d φ : ℝ) (ha : 0≤a) (hb : 0≤b) :
    phaseFreeRetainedMatrix (pairStarRetainedMatrix a b d φ) =
      pairStarRetainedMatrix a b d 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (1:Matrix Unit Unit ℂ)=1 := by
    ext i j
    cases i
    cases j
    simp [phaseFreeRetainedMatrix]
  have hB : imaginaryAmplitudeMatrix (spokeCol a b φ)=spokeCol a b 0 := by
    ext i j
    fin_cases i <;>
      simp [imaginaryAmplitudeMatrix,spokeCol,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (spokeRow a b φ)=spokeRow a b 0 := by
    ext i j
    fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,spokeRow,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,hnφ,phase_zero]
  simp only [pairStarRetainedMatrix,phaseFreeRetained_fromBlocks,
    spokePortD,phaseFreeRetained_diagonal,hB,hC,hD]

/-- Every diagonal mass and every off-diagonal coupling in the
star template has exactly the sign required by the original physical
loaded matrix realization. -/
theorem pairStarRetained_valid (a b d φ : ℝ) (hd : 0≤d) :
    (∀ i,1≤(pairStarRetainedMatrix a b d φ i i).re ∧
        (pairStarRetainedMatrix a b d φ i i).im=0) ∧
    (∀ i j,i≠j→pairStarRetainedMatrix a b d φ j i =
        -star (pairStarRetainedMatrix a b d φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairStarRetainedMatrix a b d φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply, hd]
    · cases j
      simp [pairStarRetainedMatrix,Matrix.one_apply]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j
    · fin_cases i <;> fin_cases j <;>
        simp_all [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply]
    · fin_cases i <;>
        simp [pairStarRetainedMatrix,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · fin_cases j <;>
        simp [pairStarRetainedMatrix,spokeCol,spokeRow,star_mul,phase_star,
          Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
    · cases i
      cases j
      exact (h rfl).elim
  · intro i j h
    simp [pairStarRetainedMatrix,spokePortD,Matrix.diagonal_apply,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

                                                                  
                                                                  
                                                                      
noncomputable def pairChainCoupling (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal (fun _=>Complex.I*(x:ℂ))

noncomputable def pairChainOutside (q x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainCoupling x * (centerPairMatrix q)⁻¹ * pairChainCoupling x)

                                                             
                                                               
                                                                
                
theorem pairChainOutside_eq (q x : ℝ) :
    pairChainOutside q x =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ);
         -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ),((x^2/(1+q^2):ℝ):ℂ)] := by
  unfold pairChainOutside
  rw [centerPair_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairChainCoupling,centerPairInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.diagonal_apply,Matrix.neg_apply,Fin.sum_univ_two] <;> push_cast <;>
      field_simp [show (1+(q:ℂ)^2)≠0 by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity)] <;>
      ring_nf <;> simp [Complex.I_sq,Complex.I_pow_four] <;> ring

                                                               
                                                                  
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

                                                                                                           

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior

noncomputable def pairChainPhaseB (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase φ,Complex.I*(x:ℂ)]
noncomputable def pairChainPhaseC (x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.I*(x:ℂ)*phase (-φ),Complex.I*(x:ℂ)]

noncomputable def pairChainPhaseOutside (q x φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ)

theorem pairChainPhaseOutside_eq (q x φ : ℝ) :
    pairChainPhaseOutside q x φ =
      !![((x^2/(1+q^2):ℝ):ℂ),-Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase φ;
          -Complex.I*((q*x^2/(1+q^2):ℝ):ℂ)*phase (-φ),((x^2/(1+q^2):ℝ):ℂ)] := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![phase φ,1]
  have hQ : Qᴴ=Matrix.diagonal ![phase (-φ),1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply,phase_star]
  have hb : pairChainPhaseB x φ=Q*pairChainCoupling x := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseB,Q,pairChainCoupling,Matrix.diagonal_mul,Matrix.diagonal_apply] <;> ring
  have hc : pairChainPhaseC x φ=pairChainCoupling x*Qᴴ := by
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pairChainPhaseC,pairChainCoupling,Matrix.mul_diagonal,Matrix.diagonal_apply] <;> ring
  have he : pairChainPhaseOutside q x φ=Q*pairChainOutside q x*Qᴴ := by
    simp only [pairChainPhaseOutside,pairChainOutside,hb,hc,Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_assoc]
  rw [he,pairChainOutside_eq,hQ]
  have hunit : phase φ*phase (-φ)=1 := by rw [←phase_add,add_neg_cancel,phase_zero]
  unfold Q
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul,Matrix.mul_diagonal] <;> try ring
  calc
    _=((x:ℂ)^2*(1+(q:ℂ)^2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [hunit,mul_one]

                                                                      
                                                                
                                                                 
                                       
theorem arbitrary_opposite_load_phase_realization (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1)
    (ε : ℝ) (hε : 0<ε) :
    ∃ q x a b φ : ℝ,0<q ∧ 0 ≤ x ∧ 0 ≤ a ∧ 0 ≤ b ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ=
        T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x 0=
        !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]+
          (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := real_of_complex_nonneg _ (hdiag 0)
  have h11 := real_of_complex_nonneg _ (hdiag 1)
  have h10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hskew
  obtain ⟨φ,hφ⟩ := cross_phase_exists (T 0 1)
  by_cases hz : c=0
  · have hzero : T 0 1=0 := norm_eq_zero.mp hz
    refine ⟨1,0,(T 0 0).re+ε,(T 1 1).re+ε,0,by norm_num,le_rfl,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 0)).1 hε.le,
      add_nonneg (RCLike.nonneg_iff.mp (hdiag 1)).1 hε.le,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,hzero,h10,←h00,←h11,Complex.ofReal_add] <;> ring
  · let q := c/ε
    have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hz)
    have hq : 0<q := div_pos hc' hε
    let x := Real.sqrt (c*(1+q^2)/q)
    have hxx : x^2=c*(1+q^2)/q := Real.sq_sqrt (div_nonneg (mul_nonneg hc (by positivity)) hq.le)
    have hden : 1+q^2≠0 := by positivity
    have hA : x^2/(1+q^2)=ε := by
      rw [hxx]
      dsimp [q]
      field_simp [hz,hε.ne'] <;> ring
    have hB : q*x^2/(1+q^2)=c := by
      rw [hxx];field_simp [hq.ne',hden] <;> ring
    have h10' : T 1 0= -Complex.I*(c:ℂ)*phase (-φ) := by
      rw [h10,hφ,star_mul,star_mul,star_neg,phase_star,
        show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
        show star ((c:ℝ):ℂ)=(c:ℂ) by simp [Complex.star_def]]
      ring
    refine ⟨q,x,(T 0 0).re,(T 1 1).re,φ,hq,Real.sqrt_nonneg _,
      (RCLike.nonneg_iff.mp (hdiag 0)).1,(RCLike.nonneg_iff.mp (hdiag 1)).1,?_,?_⟩
    all_goals
      rw [pairChainPhaseOutside_eq,hA,hB]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,
          ←h00,←h11,←hφ,←h10',phase_zero] <;> ring
    all_goals
      first
      | exact (show -(Complex.I*(c:ℂ)*phase φ)=T 0 1 from
          calc
            _=-Complex.I*(c:ℂ)*phase φ := by ring
            _=_ := hφ.symm)
      | exact (show -(Complex.I*(c:ℂ)*phase (-φ))=T 1 0 from
          calc
            _=-Complex.I*(c:ℂ)*phase (-φ) := by ring
            _=_ := h10'.symm)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Filter
open scoped Matrix ComplexOrder Topology

                                                                   
                                                                  
                                                                       
theorem determinant_comparison_zero_diagonal_limit (A A' : Matrix (Fin 2) (Fin 2) ℂ)
    (D D' : ℝ)
    (h : ∀ ε : ℝ,0<ε →
      D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re ≤
      D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    D*A.det.re ≤ D'*A'.det.re := by
  let f : ℝ→ℝ := fun ε=>D*(A+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  let g : ℝ→ℝ := fun ε=>D'*(A'+((ε:ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  letI : NeBot (𝓝[Set.Ioi (0:ℝ)] 0) := nhdsWithin_Ioi_neBot (le_rfl : (0:ℝ) ≤ 0)
  have he : ∀ᶠ ε in 𝓝[Set.Ioi (0:ℝ)] 0,f ε ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h ε hε
  have H := le_of_tendsto_of_tendsto hf.continuousAt.continuousWithinAt
    hg.continuousAt.continuousWithinAt he
  simpa [f,g] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

                                                                                                         

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

                                                                      
                                                                     
                              
noncomputable def pairPathRetainedMatrix (q x a b φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks (Matrix.diagonal ![(1:ℂ)+a,1+b])
    (pairChainPhaseB x φ) (pairChainPhaseC x φ) (centerPairMatrix q)

theorem pairPathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x a b φ : ℝ) :
    (pairPathRetainedMatrix q x a b φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det =
      ((1+q^2:ℝ):ℂ) *
        (1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+pairChainPhaseOutside q x φ).det := by
  have hd : IsUnit (centerPairMatrix q).det := by
    rw [centerPair_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerPairMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [pairPathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerPair_det]
  have hD : Matrix.diagonal ![(1:ℂ)+a,1+b] =
      (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply]
  rw [hD]
  unfold pairChainPhaseOutside
  rw [show (1:Matrix (Fin 2) (Fin 2) ℂ)+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+S-
      pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ=
      1+S+Matrix.diagonal ![(a:ℂ),(b:ℂ)]+
      -(pairChainPhaseB x φ*(centerPairMatrix q)⁻¹*pairChainPhaseC x φ) by abel]

theorem pairPathRetained_phaseFree (q x a b φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) :
    phaseFreeRetainedMatrix (pairPathRetainedMatrix q x a b φ) =
      pairPathRetainedMatrix q x a b 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerPairMatrix q)=centerPairMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerPairMatrix,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (pairChainPhaseB x φ)=pairChainPhaseB x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseB,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (pairChainPhaseC x φ)=pairChainPhaseC x 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,pairChainPhaseC,Matrix.diagonal_apply,
        norm_mul,Complex.norm_real,Real.norm_of_nonneg hx,hnφ,phase_zero]
  simp only [pairPathRetainedMatrix,phaseFreeRetained_fromBlocks,
    phaseFreeRetained_diagonal,hB,hC,hD]

theorem pairPathRetained_valid (q x a b φ : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ i,1 ≤ (pairPathRetainedMatrix q x a b φ i i).re ∧
        (pairPathRetainedMatrix q x a b φ i i).im=0) ∧
    (∀ i j,i≠j→pairPathRetainedMatrix q x a b φ j i =
        -star (pairPathRetainedMatrix q x a b φ i j)) ∧
    (∀ i j : Fin 2,i≠j→pairPathRetainedMatrix q x a b φ (.inl i) (.inl j)=0) ∧
    (∀ i j : Fin 2,i≠j→
        pairPathRetainedMatrix q x a b φ (.inl i) (.inr j)=0 ∧
        pairPathRetainedMatrix q x a b φ (.inr j) (.inl i)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [pairPathRetainedMatrix,Matrix.diagonal_apply,ha,hb]
    · fin_cases j <;> simp [pairPathRetainedMatrix,centerPairMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [pairPathRetainedMatrix,centerPairMatrix,pairChainPhaseB,pairChainPhaseC,
        Matrix.diagonal_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  constructor
  · intro i j h
    simp [pairPathRetainedMatrix,Matrix.diagonal_apply,h]
  · intro i j h
    simp [pairPathRetainedMatrix,pairChainPhaseB,pairChainPhaseC,Matrix.diagonal_apply,h,Ne.symm h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

                                                                                                            

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder

                                                                  
                                                            
                                                                
                                                            
theorem arbitrary_opposite_load_of_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x a b φ : ℝ,0<q→0 ≤ x→0 ≤ a→0 ≤ b→
      D*(pairPathRetainedMatrix q x a b φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re ≤
      D'*(pairPathRetainedMatrix q x a b 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 2) ℂ)
          (0 : Matrix (Fin 2) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hdiag : ∀ i,0 ≤ T i i) (hskew : star (T 1 0)= -T 0 1) :
    D*(1+S+T).det.re ≤ D'*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,a,b,φ,hq,hx,ha,hb,hT,hT0⟩ :=
    arbitrary_opposite_load_phase_realization T hdiag hskew ε hε
  have H := h q x a b φ hq hx ha hb
  rw [pairPathRetained_det,pairPathRetained_det,add_assoc (1+S),
    add_assoc (1+S'),hT,hT0,←add_assoc,←add_assoc] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0<1+q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+q^2)*(1+S+T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := by ring
    _ ≤ D'*((1+q^2)*(1+S'+
      (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
        -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)+
        (ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ)).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end


section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Genuine star tests suffice for comparison against every admissible
same-colour two-port exterior. Both its diagonal and its magnitude are
encoded by actual nonnegative physical weights. -/
theorem arbitrary_same_load_of_star_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ a b d φ : ℝ,0 ≤ a→0 ≤ b→0 ≤ d→
      D*(pairStarRetainedMatrix a b d φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re ≤
      D'*(pairStarRetainedMatrix a b d 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) Unit ℂ)
          (0 : Matrix Unit (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedSamePort T).det.re := by
  have hb : ‖T 0 1‖^2 ≤ (T 0 0).re*(T 1 1).re := by
    have H := (RCLike.nonneg_iff.mp hT.det_nonneg).1
    change 0 ≤ T.det.re at H
    rw [psd_two_det_re _ hT] at H
    linarith
  obtain ⟨a,b,d,φ,ha,hb,hd,h0,h1,h01,h10⟩ :=
    two_port_psd_spoke_representation T (fun i=>hT.diag_nonneg)
      (hT.isHermitian.apply 0 1) hb
  have hn : ‖phase φ‖=1 := by simp [phase,Complex.norm_exp,Complex.mul_re]
  have hnorm : ‖T 0 1‖=a*b := by
    rw [h01,norm_mul,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg ha hb),hn,mul_one]
  have hTrep : spokeCorrection a b d φ=T := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spokeCorrection,h0,h1,h01,h10]
  have hTzero : spokeCorrection a b d 0=alignedSamePort T := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [spokeCorrection,alignedSamePort,h0,h1,hnorm,phase_zero,Complex.star_def,Complex.conj_ofReal]
  have H := h a b d φ ha hb hd
  rw [pairStarRetained_det,pairStarRetained_det,hTrep,hTzero] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidOneInterior

/-- A same-colour Schur correction must have the zero-phase negative
real cross entry if even the rank-one load cancelling its cross entry
cannot improve the determinant over the positive real rank-one load.
This is the sign extraction needed from a strong zero-flux sector
comparison, independent of the number of interior cores in that sector. -/
theorem same_port_sign_from_cancelling_load (z : ℂ)
    (h : Complex.normSq (z+(‖z‖:ℂ))≤0) :
    z=-(‖z‖:ℂ) := by
  have h0 : Complex.normSq (z+(‖z‖:ℂ))=0 :=
    le_antisymm h (Complex.normSq_nonneg _)
  have he : z+(‖z‖:ℂ)=0 := Complex.normSq_eq_zero.mp h0
  calc
    z = (z+(‖z‖:ℂ))-(‖z‖:ℂ) := by ring
    _ = _ := by rw [he,zero_sub]

/-- For opposite colours, a three-edge chain has negative imaginary
cross load at zero phase. If alignment with the actual complex entry
cannot improve the determinant, the entry is already negative
imaginary. No assumptions on its argument are needed. -/
theorem opposite_port_sign_from_aligned_load (z : ℂ)
    (h : Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(‖z‖:ℂ))) :
    z= -Complex.I*(‖z‖:ℂ) := by
  let c := ‖z‖
  have hc : c^2=z.re*z.re+z.im*z.im := by
    rw [←Complex.normSq_apply,Complex.normSq_eq_norm_sq]
  change Complex.normSq (z+z)≤Complex.normSq (z-Complex.I*(c:ℂ)) at h
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,mul_zero,
    sub_zero,zero_add,add_zero] at h
  have hs : z.re^2+(z.im+c)^2≤0 := by nlinarith only [hc,h]
  have hx : z.re^2=0 := le_antisymm (by linarith only [hs,sq_nonneg (z.im+c)]) (sq_nonneg _)
  have hy : (z.im+c)^2=0 := le_antisymm (by linarith only [hs,sq_nonneg z.re]) (sq_nonneg _)
  have hx' : z.re=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hx)
  have hy' : z.im+c=0 := mul_self_eq_zero.mp (by simpa only [pow_two] using hy)
  apply Complex.ext
  · simp [hx']
  · simp only [Complex.mul_im,Complex.neg_re,Complex.neg_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,one_mul,zero_add]
    change z.im= -0 * 0 + -1 * c
    linarith only [hy']

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidSeparated Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Detected by the actual cancelled cross coupling, a zero-phase
same-colour physical sector must have its negative real cross sign.
This uses the comparison with the same weights on both sides. -/
theorem same_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef)
    (hcomp : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,T.PosSemidef→
      D*(1+S+T).det.re ≤ D*(1+S+alignedSamePort T).det.re) :
    SameShape S (dataOf D S) 0 := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,-1]
  let T := Jᴴ*S*J
  have hT : T.PosSemidef := hS.conjTranspose_mul_mul_same J
  have hT' : T=!![S 0 0,-S 0 1;-S 1 0,S 1 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T,J,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul,Matrix.mul_diagonal,
        Matrix.diagonal_apply]
  obtain ⟨Q,h1,h2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT.isHermitian
  have hA : (alignedSamePort T).PosSemidef := by
    rw [hTQ]
    simpa using hT.conjTranspose_mul_mul_same Qᴴ
  have H := le_of_mul_le_mul_left (hcomp T hT) hD
  rw [psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hT),
    psd_two_det_re _ ((Matrix.PosSemidef.one.add hS).add hA)] at H
  have Hn : ‖S 0 1+(‖S 0 1‖:ℂ)‖^2 ≤ 0 := by
    simp [hT',alignedSamePort,Matrix.one_apply,Matrix.add_apply] at H
    simp [H]
  have hz : S 0 1= -(‖S 0 1‖:ℂ) :=
    same_port_sign_from_cancelling_load _ (by rwa [Complex.normSq_eq_norm_sq])
  apply same_shape_zero D S hS
  rw [hz]
  exact neg_nonpos.mpr (by exact_mod_cast norm_nonneg (S 0 1))

/-- The opposite-colour comparison is tested with the background
sector itself as the outside load. The maximal cross magnitude
forces the actual zero-phase imaginary direction. -/
theorem cross_shape_of_self_load_compare (D : ℝ) (hD : 0<D)
    (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hs : ∀ i,0 ≤ S i i) (hskew : star (S 1 0)= -S 0 1)
    (hcomp :
      D*(1+S+S).det.re ≤ D*(1+S+
        (!![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
          -Complex.I*(‖S 0 1‖:ℂ),S 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re) :
    CrossShape S (dataOf D S) 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![S 0 0,-Complex.I*(‖S 0 1‖:ℂ);
      -Complex.I*(‖S 0 1‖:ℂ),S 1 1]
  have hdiag (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : ∀ i,0 ≤ T i i) :
      ∀ i,0 ≤ (1+S+T) i i := by
    intro i
    simp only [Matrix.add_apply,Matrix.one_apply_eq]
    exact add_nonneg (add_nonneg zero_le_one (hs i)) (hT i)
  have hcross (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : star (T 1 0)= -T 0 1) :
      star ((1+S+T) 1 0)= -(1+S+T) 0 1 := by
    simp [Matrix.add_apply,hskew,hT,star_add,Matrix.one_apply] <;> ring
  have hAd : ∀ i,0 ≤ A i i := by
    intro i
    fin_cases i
    · simpa [A] using hs 0
    · simpa [A] using hs 1
  have hAk : star (A 1 0)= -A 0 1 := by
    simp [A,star_mul,star_neg,Complex.star_def,Complex.conj_I,Complex.conj_ofReal] <;> ring
  have H := le_of_mul_le_mul_left hcomp hD
  change (1+S+S).det.re ≤ (1+S+A).det.re at H
  rw [cross_two_det_re _ (hdiag S hs) (hcross S hskew),
    cross_two_det_re _ (hdiag A hAd) (hcross A hAk)] at H
  have Hn : Complex.normSq (S 0 1+S 0 1) ≤
      Complex.normSq (S 0 1-Complex.I*(‖S 0 1‖:ℂ)) := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq]
    simpa [A,Matrix.add_apply,Matrix.one_apply,sub_eq_add_neg,neg_mul] using H
  have hz := opposite_port_sign_from_aligned_load (S 0 1) Hn
  exact cross_shape_zero D S hs hskew ⟨‖S 0 1‖,norm_nonneg _,hz⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end



section

/- Exact source component BenzenoidAnySchurColourParityV1 d82222cd09b48d02e736ef04f17ec76162601ec3 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

noncomputable def colourSignature {ι : Type*} [DecidableEq ι] (c : ι→Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun i=>if c i then 1 else -1)

lemma colourSignature_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι→Bool) :
    colourSignature c*colourSignature c=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    cases hc : c i <;> simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,hc]
  · simp [colourSignature,Matrix.diagonal_mul,Matrix.one_apply,h]

lemma colour_signature_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (i : m) (j : n) :
    (colourSignature cm*B*colourSignature cn) i j =
      if cm i=cn j then B i j else -B i j := by
  simp only [colourSignature,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi : cm i <;> cases hj : cn j <;> simp [hi,hj] <;> ring

lemma colour_signature_adjoint_rect {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (cm : m→Bool) (cn : n→Bool) (B : Matrix m n ℂ) (C : Matrix n m ℂ)
    (hp : ∀ i j,star (C j i)=if cm i=cn j then B i j else -B i j) :
    Cᴴ=colourSignature cm*B*colourSignature cn := by
  ext i j
  exact (hp i j).trans (colour_signature_rect cm cn B i j).symm

lemma colour_signature_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (c : ι→Bool) (hD : IsUnit D.det)
    (hform : Dᴴ=colourSignature c*D*colourSignature c) :
    (D⁻¹)ᴴ=colourSignature c*D⁻¹*colourSignature c := by
  let J := colourSignature c
  have hJJ : J*J=1 := colourSignature_sq c
  have hDstar : IsUnit Dᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hD.star
  have hd := Matrix.mul_nonsing_inv D hD
  have hInv : Dᴴ⁻¹=J*D⁻¹*J := by
    have H : Dᴴ*(J*D⁻¹*J)=1 := by
      change Dᴴ=J*D*J at hform
      rw [hform]
      calc
        _ = J*D*(J*J)*D⁻¹*J := by noncomm_ring
        _ = _ := by rw [hJJ,mul_one,mul_assoc J D D⁻¹,hd,mul_one,hJJ]
    exact ((Matrix.nonsing_inv_mul_cancel_left Dᴴ (J*D⁻¹*J) hDstar).symm.trans (by rw [H,mul_one])).symm
  rw [Matrix.conjTranspose_nonsing_inv,hInv]

/-- Elimination of arbitrary accumulated physical outside Schur loads
preserves the two-colour adjoint parity at the retained ports. -/
theorem schur_colour_signature {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (cm : m→Bool) (cn : n→Bool) (hD : IsUnit D.det)
    (ha : Aᴴ=colourSignature cm*A*colourSignature cm)
    (hb : Bᴴ=colourSignature cn*C*colourSignature cm)
    (hc : Cᴴ=colourSignature cm*B*colourSignature cn)
    (hd : Dᴴ=colourSignature cn*D*colourSignature cn) :
    let T := A-B*D⁻¹*C
    Tᴴ=colourSignature cm*T*colourSignature cm := by
  dsimp only
  let J := colourSignature cm
  let K := colourSignature cn
  have hk : K*K=1 := colourSignature_sq cn
  have hi := colour_signature_inverse D cn hD hd
  rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,ha,hb,hc,hi]
  change J*A*J-(J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(A-B*D⁻¹*C)*J
  have H : (J*B*K)*(K*D⁻¹*K*(K*C*J))=J*(B*(D⁻¹*C))*J := by
    calc
      _ = J*(B*((K*K)*D⁻¹*(K*K)*C))*J := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hk];simp [Matrix.mul_assoc]
  rw [H,Matrix.mul_sub,Matrix.sub_mul]
  simp only [Matrix.mul_assoc]

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAnySchurAccretiveEliminationV1 6438b0e33f4ea18224868074ffaf91d9ada6dde5 -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

/-- Elimination preserves the positive semidefinite Hermitian part of
a block matrix, even with general non-Hermitian cross blocks. This is
the outside-load estimate when several genuinely adjacent physical
core sectors have already been Schur-eliminated. -/
theorem accretive_schur_hermitianPart {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (C : Matrix n m ℂ) (D : Matrix n n ℂ)
    (hD : IsUnit D.det)
    (hpos : (Matrix.fromBlocks A B C D+(Matrix.fromBlocks A B C D)ᴴ).PosSemidef) :
    let T := A-B*D⁻¹*C
    (T+Tᴴ).PosSemidef := by
  classical
  let M := Matrix.fromBlocks A B C D
  let T := A-B*D⁻¹*C
  let F : Matrix (m⊕n) (m⊕Fin 0) ℂ :=
    Matrix.fromBlocks (1:Matrix m m ℂ) 0 (-(D⁻¹*C)) 0
  let N : Matrix (m⊕Fin 0) (m⊕Fin 0) ℂ := Matrix.fromBlocks T 0 0 0
  have hInv : D*D⁻¹=1 := Matrix.mul_nonsing_inv D hD
  have hcan : D*(-(D⁻¹*C))= -C := by
    rw [Matrix.mul_neg,←Matrix.mul_assoc,hInv,Matrix.one_mul]
  have hMF : M*F=Matrix.fromBlocks T (0:Matrix m (Fin 0) ℂ)
        (0:Matrix n m ℂ) (0:Matrix n (Fin 0) ℂ) := by
    unfold M F T
    rw [Matrix.fromBlocks_multiply,hcan]
    simp [Matrix.mul_neg,Matrix.mul_assoc,sub_eq_add_neg]
  have hF : Fᴴ*M*F=N := by
    rw [Matrix.mul_assoc,hMF]
    unfold F N
    rw [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]
    simp
  have hF' : Fᴴ*Mᴴ*F=Nᴴ := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using congrArg Matrix.conjTranspose hF
  have H := hpos.conjTranspose_mul_mul_same F
  change (Fᴴ*(M+Mᴴ)*F).PosSemidef at H
  rw [Matrix.mul_add,Matrix.add_mul,hF,hF'] at H
  have H' := H.submatrix (Sum.inl : m→m⊕Fin 0)
  have he : (N+Nᴴ).submatrix (Sum.inl : m→m⊕Fin 0) Sum.inl=T+Tᴴ := by
    ext i j
    rfl
  change (T+Tᴴ).PosSemidef
  rwa [he] at H'

end Astra2.BenzenoidOneInterior

/- Exact source component BenzenoidAdjacentImaginaryBlockPositiveV1 460155f4b53697a69b3e9d2b68e1b3e02717e892 -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- Fresh standalone proof of the positive determinant of the
imaginary-coupled positive definite colour blocks. This rederives a
needed dependency rather than claiming restoration of the unavailable
old source BenzenoidTwoAdjacentBlockPositiveV2. -/
theorem imaginary_block_det_positive {m n : Type*}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (P : Matrix m m ℂ) (Q : Matrix n n ℂ) (K : Matrix m n ℂ)
    (hP : P.PosDef) (hQ : Q.PosDef) :
    0<(Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q).det := by
  rw [Astra2.BenzenoidOneInterior.det_sector_schur _ _ _ _ hP.isUnit]
  have hs : Q-(-Complex.I • Kᴴ)*P⁻¹*(-Complex.I • K)=Q+Kᴴ*P⁻¹*K := by
    rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have h : (-Complex.I)*(-Complex.I)=(-1:ℂ) := by
      calc
        _=Complex.I^2 := by ring
        _=_ := Complex.I_sq
    rw [h,neg_one_smul,sub_neg_eq_add,Matrix.mul_assoc]
  rw [hs]
  exact mul_pos hP.det_pos (hQ.add_posSemidef (hP.inv.posSemidef.conjTranspose_mul_mul_same K)).det_pos

end Astra2.BenzenoidTwoAdjacent

/- Exact source component BenzenoidAnyAccretiveColourDetPositiveV1 8e4565626c5753d6e12bece5e7c5059b4d09cbea -/

namespace Astra2.BenzenoidOneInterior
open Matrix
open scoped Matrix ComplexOrder

lemma accretive_half_posDef {κ : Type*} [Fintype κ]
    (R : Matrix κ κ ℂ) (hR : (R+R).PosDef) : R.PosDef := by
  have H := hR.smul (show 0<(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (R+R)=R := by
    ext i j
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul] <;> ring
  rwa [he] at H

/-- A matrix with strictly positive Hermitian part and the actual
same-colour Hermitian / opposite-colour skew-Hermitian parity has
strictly positive real determinant. Unlike the basic bipartite
resolvent, its same-colour blocks can contain arbitrary genuine
previous Schur loads. -/
theorem accretive_colour_det_positive {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (color : ι→Bool)
    (hacc : (M+Mᴴ).PosDef)
    (hp : ∀ i j,star (M j i)=if color i=color j then M i j else -M i j) :
    0<M.det := by
  classical
  let X := {i : ι // color i≠false}
  let Y := {i : ι // ¬color i≠false}
  let P : Matrix X X ℂ := M.submatrix Subtype.val Subtype.val
  let Q : Matrix Y Y ℂ := M.submatrix Subtype.val Subtype.val
  let K : Matrix X Y ℂ := fun i j=>Complex.I*M i.val j.val
  have hx (i : X) : color i.val=true := by
    have H := i.property
    cases he : color i.val <;> simp_all
  have hy (i : Y) : color i.val=false := not_not.mp i.property
  have hP : P.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hx i).trans (hx j).symm))
  have hQ : Q.IsHermitian := by
    ext i j
    exact (hp i.val j.val).trans (if_pos ((hy i).trans (hy j).symm))
  have hP2 : (P+P).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : X→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : X→ι) Subtype.val=P+Pᴴ := by ext i j;rfl
    rwa [he,hP.eq] at H
  have hQ2 : (Q+Q).PosDef := by
    have H := hacc.submatrix (e:=(Subtype.val : Y→ι)) Subtype.val_injective
    have he : (M+Mᴴ).submatrix (Subtype.val : Y→ι) Subtype.val=Q+Qᴴ := by ext i j;rfl
    rwa [he,hQ.eq] at H
  have he : M.submatrix (splitColor color false) (splitColor color false)=
      Matrix.fromBlocks P (-Complex.I • K) (-Complex.I • Kᴴ) Q := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · rfl
    · change M i.val j.val= -Complex.I*(Complex.I*M i.val j.val)
      calc
        _ = -((Complex.I)^2)*M i.val j.val := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · have hne : color j.val≠color i.val := by rw [hx,hy];decide
      have hh := hp j.val i.val
      rw [if_neg hne] at hh
      have hs := congrArg star hh
      have hm : M i.val j.val= -star (M j.val i.val) := by simpa only [star_star,star_neg] using hs
      change M i.val j.val= -Complex.I*star (Complex.I*M j.val i.val)
      rw [hm,star_mul,show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I]]
      calc
        _ = (Complex.I)^2*star (M j.val i.val) := by rw [Complex.I_sq];ring
        _ = _ := by ring
    · rfl
  rw [←Matrix.det_submatrix_equiv_self (splitColor color false) M,he]
  exact Astra2.BenzenoidTwoAdjacent.imaginary_block_det_positive P Q K (accretive_half_posDef P hP2) (accretive_half_posDef Q hQ2)

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

noncomputable def alignedOppositePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);-Complex.I*(‖T 0 1‖:ℂ),T 1 1]

                                                             
                                                                  
                                                                    
                                    
theorem align_opposite_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : star (T 1 0)= -T 0 1) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedOppositePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      (∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        ((∀ i,0 ≤ S i i) ∧ star (S 1 0)= -S 0 1)→
        (∀ i,0 ≤ (Qᴴ*S*Q) i i) ∧ star ((Qᴴ*S*Q) 1 0)= -(Qᴴ*S*Q) 0 1) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedOppositePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := cross_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0= -star (T 0 1) := by
    simpa only [star_star,star_neg] using congrArg star hT
  have hTalign : alignedOppositePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedOppositePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one];ring
        _=T 0 1*star q := by rw [←mul_assoc];exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0= -Complex.I*(‖T 0 1‖:ℂ) := by
        calc
          _=q*(-star (T 0 1)) := by rw [hT10]
          _=q*(-star ((-Complex.I*(‖T 0 1‖:ℂ))*q)) :=
            congrArg (fun z : ℂ=>q*(-star z)) hz
          _=(-Complex.I*(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_mul,star_neg,
              show star Complex.I= -Complex.I by simp [Complex.star_def,Complex.conj_I],
              show star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) by simp [Complex.star_def]]
            ring
          _=_ := by rw [hq,mul_one]
      rw [h]
      ring
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  have Hdiag (S : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
    rw [hQ]
    unfold Q
    fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
    change star q*S 1 1*q=S 1 1
    rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
  have Hnorm (S : Matrix (Fin 2) (Fin 2) ℂ) : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
  refine ⟨Q,h₁,h₂,hTalign,?_,?_,?_⟩
  · intro d S
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S hS
    refine ⟨fun i=>by rw [Hdiag];exact hS.1 i,?_⟩
    rw [hQ]
    unfold Q
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,star_mul,hS.2]
  · intro S
    have heq : Qᴴ*(1+S+alignedOppositePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedOppositePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedOppositePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedOppositePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

                                                                                                       

end









section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The actual bicyclic graph with a figure-eight core has an outside
leaf whenever it has any vertex outside the core. The graph's degree
sum leaves exactly two excess degrees, both at the common core vertex. -/
theorem figure_eight_outside_leaf {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hcard : G.edgeFinset.card=Fintype.card V+1)
    (r : Fin 5 → V) (hr : Function.Injective r)
    (hcore : ∀ i j,G.Adj (r i) (r j) ↔ figureEightAdj i j)
    (hproper : ∃ v : V,v∉Finset.univ.image r) :
    ∃ v : V,v∉Finset.univ.image r ∧ G.degree v=1 := by
  classical
  let C := Finset.univ.image r
  letI : Nontrivial V := ⟨r 0,r 1,hr.ne (by decide)⟩
  have hinner (i : Fin 5) : (G.neighborFinset (r i)∩C).card=(if i=0 then 4 else 2) := by
    let N := Finset.univ.filter (figureEightAdj i)
    have he : G.neighborFinset (r i)∩C=N.image r := by
      ext v
      simp only [C,N,Finset.mem_inter,SimpleGraph.mem_neighborFinset,
        Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨h,⟨j,rfl⟩⟩
        exact ⟨j,(hcore i j).mp h,rfl⟩
      · rintro ⟨j,h,rfl⟩
        exact ⟨(hcore i j).mpr h,j,rfl⟩
    rw [he,Finset.card_image_of_injective _ hr]
    change (Finset.univ.filter (figureEightAdj i)).card=_
    have f0 : Finset.univ.filter (figureEightAdj 0)={1,2,3,4} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f1 : Finset.univ.filter (figureEightAdj 1)={0,2} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f2 : Finset.univ.filter (figureEightAdj 2)={0,1} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f3 : Finset.univ.filter (figureEightAdj 3)={0,4} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    have f4 : Finset.univ.filter (figureEightAdj 4)={0,3} := by
      ext j;fin_cases j <;> simp [figureEightAdj]
    fin_cases i
    · change (Finset.univ.filter (figureEightAdj 0)).card=4
      rw [f0];decide
    · change (Finset.univ.filter (figureEightAdj 1)).card=2
      rw [f1];decide
    · change (Finset.univ.filter (figureEightAdj 2)).card=2
      rw [f2];decide
    · change (Finset.univ.filter (figureEightAdj 3)).card=2
      rw [f3];decide
    · change (Finset.univ.filter (figureEightAdj 4)).card=2
      rw [f4];decide
  by_contra hn
  push Not at hn
  let base (v : V) : ℕ := 2+if v=r 0 then 2 else 0
  have hbase (v : V) : base v≤G.degree v := by
    by_cases h : v∈C
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      have hh := Finset.card_le_card (Finset.inter_subset_left : G.neighborFinset (r i)∩C⊆G.neighborFinset (r i))
      rw [hinner,G.card_neighborFinset_eq_degree] at hh
      by_cases hi : i=0 <;> simpa [base,hr.eq_iff,hi] using hh
    · have h0 : v≠r 0 := fun h'=>h (h'.symm ▸ Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩)
      have hd := hconn.preconnected.degree_pos_of_nontrivial v
      have hh := hn v h
      simp [base,h0]
      omega
  have htotal : (∑ v : V,base v)=∑ v : V,G.degree v := by
    rw [G.sum_degrees_eq_twice_card_edges,hcard]
    simp [base,Finset.sum_add_distrib]
    omega
  have hdeg (v : V) : G.degree v=base v :=
    (((Finset.sum_eq_sum_iff_of_le fun v (_ : v∈Finset.univ)=>hbase v).mp htotal) v (Finset.mem_univ _)).symm
  have hstable (u v : V) (had : G.Adj u v) (hu : u∈C) : v∈C := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    have hc : (G.neighborFinset (r i)).card≤(G.neighborFinset (r i)∩C).card := by
      rw [G.card_neighborFinset_eq_degree,hdeg,hinner]
      by_cases hi : i=0 <;> simp [base,hr.eq_iff,hi]
    have he : G.neighborFinset (r i)∩C=G.neighborFinset (r i) :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left hc
    have hv : v∈G.neighborFinset (r i) := (G.mem_neighborFinset (r i) v).mpr had
    rw [←he] at hv
    exact (Finset.mem_inter.mp hv).2
  obtain ⟨w,hw⟩ := hproper
  obtain ⟨p⟩ := hconn.preconnected (r 0) w
  have along {a b : V} (p : G.Walk a b) : a∈C→b∈C := by
    induction p with
    | nil => exact id
    | @cons a b c hab q ih =>
      intro ha
      exact ih (hstable a b hab ha)
  exact hw (along p (Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩))

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

/-- The actual two opposite triple vertices give a genuine outside
dual leaf unless the benzenoid is its five-cell figure-eight core. -/
theorem shared_figure_eight_physical_leaf (H : Finset Cell)
    [DecidableRel (cellGraph.induce (H : Set Cell)).Adj] (hB : IsBenzenoid H)
    (a b : ℤ) (k : Fin 3)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k)
    (hproper : ∃ c∈H,c∉Finset.univ.image (sharedCore a b k)) :
    ∃ c : ↑(H : Set Cell),c.val∉Finset.univ.image (sharedCore a b k) ∧
      (cellGraph.induce (H : Set Cell)).degree c=1 := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let C := Finset.univ.image (sharedCore a b k)
  have hcsub : C⊆H := by change Finset.univ.image (sharedCore a b k)⊆H;rw [sharedCore_image];exact Finset.union_subset hu hv
  let r : Fin 5 → ↑(H : Set Cell) := fun i=>⟨sharedCore a b k i,hcsub (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)⟩
  have hr : Function.Injective r := fun i j h=>
    sharedCore_injective a b k (congrArg Subtype.val h)
  have hcore (i j : Fin 5) : G.Adj (r i) (r j) ↔ figureEightAdj i j := sharedCore_adj a b k i j
  have hcy (u : ↑(H : Set Cell)) (p : G.Walk u u) (hp : p.IsCycle)
      (x y : ↑(H : Set Cell)) (had : p.toSubgraph.Adj x y) :
      (∃ i : Fin 5,x=r i) ∧ (∃ j : Fin 5,y=r j) := by
    obtain ⟨w,hw,hx,hy⟩ := dual_cycle_edge_has_full_triangle H hB p hp x y had
    have Hsub : cellsOf w⊆C := by
      change cellsOf w⊆Finset.univ.image (sharedCore a b k)
      rw [sharedCore_image]
      rcases huniq w hw with h|h
      · rw [h]; exact Finset.subset_union_left
      · rw [h]; exact Finset.subset_union_right
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (Hsub hx)
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (Hsub hy)
    exact ⟨⟨i,Subtype.ext hi.symm⟩,⟨j,Subtype.ext hj.symm⟩⟩
  have tree := figure_eight_delete_two_tree G hB.2.1 r hr hcore hcy
  let G1 := G.deleteEdges {s(r 1,r 2)}
  let G2 := G1.deleteEdges {s(r 3,r 4)}
  have h12 : G.Adj (r 1) (r 2) := (hcore 1 2).mpr (by simp [figureEightAdj])
  have h34 : G1.Adj (r 3) (r 4) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨(hcore 3 4).mpr (by simp [figureEightAdj]),?_⟩
    simp [Sym2.eq_iff,hr.eq_iff]
  have hcd := (SimpleGraph.isTree_iff_connected_and_card.mp tree).2
  change G2.edgeSet.ncard+1=Nat.card ↑(H : Set Cell) at hcd
  have hcd1 := Set.ncard_sdiff_singleton_add_one (G.mem_edgeSet.mpr h12)
  have hcd2 := Set.ncard_sdiff_singleton_add_one (G1.mem_edgeSet.mpr h34)
  rw [←SimpleGraph.edgeSet_deleteEdges] at hcd1 hcd2
  change G1.edgeSet.ncard+1=G.edgeSet.ncard at hcd1
  change G2.edgeSet.ncard+1=G1.edgeSet.ncard at hcd2
  have hgcard : G.edgeFinset.card=Fintype.card ↑(H : Set Cell)+1 := by
    rw [SimpleGraph.edgeFinset_card,Set.fintypeCard_eq_ncard,←Nat.card_eq_fintype_card]
    omega
  have him (v : ↑(H : Set Cell)) : v∈Finset.univ.image r ↔ v.val∈C := by
    simp [C,r,Subtype.ext_iff]
  obtain ⟨w,hw,hout⟩ := hproper
  let w' : ↑(H : Set Cell) := ⟨w,hw⟩
  obtain ⟨c,hc,hdeg⟩ := figure_eight_outside_leaf G hB.2.1 hgcard r hr hcore
    ⟨w',fun h=>hout ((him w').mp h)⟩
  exact ⟨c,fun h=>hc ((him c).mpr h),hdeg⟩

/-- Every original physical two-opposite-core set is a five-cell
figure-eight followed by genuine single-edge leaf grafts. -/
theorem shared_figure_eight_graft_order (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (k : Fin 3)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k) :
    GraftedCells (Finset.univ.image (sharedCore a b k)) H := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    let C := Finset.univ.image (sharedCore a b k)
    have hC : C⊆H := by change Finset.univ.image (sharedCore a b k)⊆H;rw [sharedCore_image];exact Finset.union_subset hu hv
    by_cases h : H=C
    · rw [h]; exact GraftedCells.base
    · have hproper : ∃ w∈H,w∉C := by
        by_contra hn
        push_neg at hn
        exact h (Finset.Subset.antisymm hn hC)
      obtain ⟨u,hn,hdeg⟩ := shared_figure_eight_physical_leaf H hB a b k hu hv huniq hproper
      let S := H.erase u.val
      have hBS : IsBenzenoid S := benzenoid_erase_dual_leaf H hB u hdeg
      have hs : S⊂H := Finset.erase_ssubset u.property
      have hCs : C⊆S := by
        intro w hw
        apply Finset.mem_erase.mpr
        exact ⟨fun e=>hn (e ▸ hw),hC hw⟩
      have hsubL : cellsOf (sharedLeft a b k)⊆C := by
        change cellsOf (sharedLeft a b k)⊆Finset.univ.image (sharedCore a b k)
        rw [sharedCore_image]
        exact Finset.subset_union_left
      have hsubR : cellsOf (sharedRight a b k)⊆C := by
        change cellsOf (sharedRight a b k)⊆Finset.univ.image (sharedCore a b k)
        rw [sharedCore_image]
        exact Finset.subset_union_right
      have huniqS (w : Vertex) (hw : cellsOf w⊆S) :
          w=sharedLeft a b k∨w=sharedRight a b k :=
        huniq w (fun x hx=>Finset.mem_of_mem_erase (hw hx))
      have below := ih S hs hBS (hsubL.trans hCs) (hsubR.trans hCs) huniqS
      have hnew : u.val∉S := by simp [S]
      obtain ⟨v,hv',hvuniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hvS : v.val∈S := Finset.mem_erase.mpr
        ⟨fun e=>hv'.ne (Subtype.ext e.symm),v.property⟩
      have hneighbor : ∃! d : Cell,d∈S∧cellGraph.Adj u.val d := by
        refine ⟨v.val,⟨hvS,hv'⟩,?_⟩
        rintro d ⟨hd,hud⟩
        let d' : ↑(H : Set Cell) := ⟨d,Finset.mem_of_mem_erase hd⟩
        have h : (cellGraph.induce (H : Set Cell)).Adj u d' := hud
        exact congrArg Subtype.val (hvuniq d' h)
      have out := GraftedCells.add _ _ below hnew hneighbor
      simpa only [S,Finset.insert_erase u.property] using out

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Finset

def Peelable (A : Finset Cell) (r : Cell) : Prop :=
  ∀ E : Finset Cell,Disjoint A E →
    (∀ c∈A,c≠r→∀ e∈E,¬cellGraph.Adj c e) →
    IsBenzenoid (A∪E) → IsBenzenoid (insert r E)

/-- Strip all grafts of one branch while retaining its root and any other
    disjoint physical cells meeting that branch only through the root. -/
theorem peel_graft_cluster (K A E : Finset Cell)
    (hg : GraftedCells K A)
    (hdisj : Disjoint A E)
    (hcross : ∀ c∈A, c∉K → ∀ e∈E, ¬cellGraph.Adj c e)
    (hB : IsBenzenoid (A∪E)) :
    IsBenzenoid (K∪E) := by
  classical
  induction hg with
  | base => exact hB
  | add S c hg hc hneighbor ih =>
    have hcr : c∉K := fun h=>hc (grafted_core_subset hg h)
    have hcE : c∉E := fun h =>
      Finset.disjoint_left.mp hdisj (by simp : c∈insert c S) h
    let H := insert c S ∪ E
    let u : ↑(H : Set Cell) := ⟨c,by simp [H]⟩
    obtain ⟨d,hd,hunique⟩ := hneighbor
    let d' : ↑(H : Set Cell) := ⟨d,by simp [H,hd.1]⟩
    have hdeg : (cellGraph.induce (H:Set Cell)).degree u=1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      refine ⟨d',hd.2,?_⟩
      intro e he
      have heAdj : cellGraph.Adj c e.val := he
      have heE : e.val∉E := fun h =>
        hcross c (by simp) hcr e.val h heAdj
      have hne : e.val≠c := fun eq => he.ne (Subtype.ext eq.symm)
      have heS : e.val∈S := by
        have hmem : e.val∈H := e.property
        simpa [H,heE,hne] using hmem
      exact Subtype.ext (hunique e.val ⟨heS,heAdj⟩)
    have hs := benzenoid_erase_dual_leaf H hB u hdeg
    have heq : H.erase u.val=S∪E := by
      ext w
      change w∈(insert c S∪E).erase c ↔ w∈S∪E
      by_cases hw : w=c
      · subst w; simp [hc,hcE]
      · simp [hw]
    rw [heq] at hs
    have ds : Disjoint S E :=
      Finset.disjoint_left.mpr fun w hw he =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hw) he
    have crossS : ∀ c∈S, c∉K → ∀ e∈E, ¬cellGraph.Adj c e :=
      fun w hw hwr e he => hcross w (Finset.mem_insert_of_mem hw) hwr e he
    exact ih ds crossS hs


/-- An entire physical branch in the three-sector decomposition is a
    connected hole-free benzenoid in its own right. -/
theorem one_sector_benzenoid_peelable (A B C : Finset Cell) (r s t : Cell)
    (hr : r∈A) (hs : s∈B) (ht : t∈C)
    (gB : Peelable B s) (gC : Peelable C t)
    (dAB : Disjoint A B) (dAC : Disjoint A C) (dBC : Disjoint B C)
    (cAB : ∀ u∈A, ∀ v∈B, cellGraph.Adj u v → u=r ∧ v=s)
    (cAC : ∀ u∈A, ∀ v∈C, cellGraph.Adj u v → u=r ∧ v=t)
    (cBC : ∀ u∈B, ∀ v∈C, cellGraph.Adj u v → u=s ∧ v=t)
    (hrs : cellGraph.Adj r s) (hst : cellGraph.Adj s t) (htr : cellGraph.Adj t r)
    (hH : IsBenzenoid (A∪B∪C)) :
    IsBenzenoid A := by
  classical
  have hsA : s∉A := fun h => Finset.disjoint_left.mp dAB h hs
  have htA : t∉A := fun h => Finset.disjoint_left.mp dAC h ht
  have hst' : s≠t := hst.ne
  have bdisj : Disjoint B (A∪C) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_union.mp he with h|h
    · exact Finset.disjoint_left.mp dAB h hw
    · exact Finset.disjoint_left.mp dBC hw h
  have bx : ∀ u∈B, u≠s → ∀ e∈A∪C, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_union.mp he with h|h
    · exact hne (cAB e h u hu ha.symm).2
    · exact hne (cBC u hu e h ha).1
  have hH₁ : IsBenzenoid (B∪(A∪C)) := by
    simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hH
  have cutB := gB (A∪C) bdisj bx hH₁
  have cdisj : Disjoint C (insert s A) := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    rcases Finset.mem_insert.mp he with rfl|h
    · exact Finset.disjoint_left.mp dBC hs hw
    · exact Finset.disjoint_left.mp dAC h hw
  have cx : ∀ u∈C, u≠t → ∀ e∈insert s A, ¬cellGraph.Adj u e := by
    intro u hu hne e he ha
    rcases Finset.mem_insert.mp he with heq|h
    · rw [heq] at ha
      exact hne (cBC s hs u hu ha.symm).2
    · exact hne (cAC e h u hu ha.symm).2
  have hH₂ : IsBenzenoid (C∪insert s A) := by
    simpa [Finset.union_insert,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cutB
  have cutC := gC (insert s A) cdisj cx hH₂
  let T := insert t (insert s A)
  let u : ↑(T:Set Cell) := ⟨t,by simp [T]⟩
  let v : ↑(T:Set Cell) := ⟨r,by simp [T,hr]⟩
  let w : ↑(T:Set Cell) := ⟨s,by simp [T]⟩
  have honly : ∀ j, (cellGraph.induce (T:Set Cell)).Adj u j → j=v ∨ j=w := by
    intro j hj
    have hAdj : cellGraph.Adj t j.val := hj
    have hjm : j.val=t ∨ j.val=s ∨ j.val∈A := by simpa [T] using j.property
    rcases hjm with h|h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Or.inr (Subtype.ext h)
    · have he := (cAC j.val h t ht hAdj.symm).1
      exact Or.inl (Subtype.ext he)
  have cutTip := benzenoid_erase_triangle_tip T cutC u v w htr hrs hst honly
  have heq : T.erase u.val=insert s A := by
    ext d
    change d∈(insert t (insert s A)).erase t ↔ d∈insert s A
    by_cases h : d=t
    · subst d; simp [htA,hst'.symm]
    · simp [h]
  rw [heq] at cutTip
  let U := insert s A
  let u' : ↑(U:Set Cell) := ⟨s,by simp [U]⟩
  let v' : ↑(U:Set Cell) := ⟨r,by simp [U,hr]⟩
  have hdegree : (cellGraph.induce (U:Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrs.symm,?_⟩
    intro j hj
    have hAdj : cellGraph.Adj s j.val := hj
    have hjm : j.val=s ∨ j.val∈A := by simpa [U] using j.property
    rcases hjm with h|h
    · exact False.elim (hAdj.ne h.symm)
    · exact Subtype.ext (cAB j.val h s hs hAdj.symm).1
  have cutLast := benzenoid_erase_dual_leaf U cutTip u' hdegree
  have heq' : U.erase u'.val=A := by
    ext d
    change d∈(insert s A).erase s ↔ d∈A
    by_cases h : d=s
    · subst d; simp [hsA]
    · simp [h]
  rwa [heq'] at cutLast

/-- The three rooted physical sectors are each benzenoid. -/
theorem cluster_sectors_benzenoid (base : Fin 3 → Finset Cell) (core : Fin 3 → Cell) (H : Finset Cell)
    (p : ClusterPartition base core H) (hB : IsBenzenoid H)
    (hpeel : ∀ i,Peelable (p.part i) (core i))
    (ht : ∀ i j, i≠j → cellGraph.Adj (core i) (core j)) :
    ∀ i, IsBenzenoid (p.part i) := by
  classical
  have hroot (i : Fin 3) : core i∈p.part i :=
    p.root_mem i
  have hU : p.part 0∪p.part 1∪p.part 2=H := by
    ext c
    simp only [Finset.mem_union,p.cover]
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨i,hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
  intro i
  fin_cases i
  · exact one_sector_benzenoid_peelable _ _ _ _ _ _ (hroot 0) (hroot 1) (hroot 2)
      (hpeel 1) (hpeel 2) (p.disj 0 1 (by decide)) (p.disj 0 2 (by decide))
      (p.disj 1 2 (by decide)) (p.cross 0 1 (by decide)) (p.cross 0 2 (by decide))
      (p.cross 1 2 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide)) (ht 2 0 (by decide)) (by change IsBenzenoid (p.part 0∪p.part 1∪p.part 2); rw [hU]; exact hB)
  · apply one_sector_benzenoid_peelable (p.part 1) (p.part 2) (p.part 0) (core 1) (core 2) (core 0)
      (hroot 1) (hroot 2) (hroot 0) (hpeel 2) (hpeel 0)
      (p.disj 1 2 (by decide)) (p.disj 1 0 (by decide)) (p.disj 2 0 (by decide))
      (p.cross 1 2 (by decide)) (p.cross 1 0 (by decide)) (p.cross 2 0 (by decide))
      (ht 1 2 (by decide)) (ht 2 0 (by decide)) (ht 0 1 (by decide))
    rw [show p.part 1∪p.part 2∪p.part 0=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB
  · apply one_sector_benzenoid_peelable (p.part 2) (p.part 0) (p.part 1) (core 2) (core 0) (core 1)
      (hroot 2) (hroot 0) (hroot 1) (hpeel 0) (hpeel 1)
      (p.disj 2 0 (by decide)) (p.disj 2 1 (by decide)) (p.disj 0 1 (by decide))
      (p.cross 2 0 (by decide)) (p.cross 2 1 (by decide)) (p.cross 0 1 (by decide))
      (ht 2 0 (by decide)) (ht 0 1 (by decide)) (ht 1 2 (by decide))
    rw [show p.part 2∪p.part 0∪p.part 1=H by
      simpa [Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using hU]
    exact hB


end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph

/-- A physical branch with a whole triangular cluster attached through
one distinguished root is peelable in the same sense as a singleton
graft branch. This is a genuine erasure of the other two triangle tips. -/
theorem peelable_triangle_cluster (r x y : Cell) (A : Finset Cell)
    (hrx : cellGraph.Adj r x) (hry : cellGraph.Adj r y) (hxy : cellGraph.Adj x y)
    (hg : GraftedCells {r,x,y} A) : Peelable A r := by
  classical
  intro E hdisj hcross hB
  have hsub : ({r,x,y}:Finset Cell)⊆A := grafted_core_subset hg
  have hr : r∈A := hsub (by simp)
  have hx : x∈A := hsub (by simp)
  have hy : y∈A := hsub (by simp)
  have hxE : x∉E := fun h=>Finset.disjoint_left.mp hdisj hx h
  have hyE : y∉E := fun h=>Finset.disjoint_left.mp hdisj hy h
  have H := peel_graft_cluster {r,x,y} A E hg hdisj
    (fun c hc hn e he=>hcross c hc (fun h=>hn (by simp [h])) e he) hB
  let T := insert y (insert x (insert r E))
  have hT : IsBenzenoid T := by
    have H' : ({r,x,y}:Finset Cell)∪E=T := by ext w; simp [T,or_assoc,or_comm,or_left_comm]
    rwa [H'] at H
  let u : ↑(T : Set Cell) := ⟨y,by simp [T]⟩
  let v : ↑(T : Set Cell) := ⟨r,by simp [T]⟩
  let w : ↑(T : Set Cell) := ⟨x,by simp [T]⟩
  have honly : ∀ j,(cellGraph.induce (T : Set Cell)).Adj u j → j=v∨j=w := by
    intro j h
    have had : cellGraph.Adj y j.val := h
    have hm : j.val=y∨j.val=x∨j.val=r∨j.val∈E := by simpa [T] using j.property
    rcases hm with he|he|he|he
    · exact False.elim (had.ne he.symm)
    · exact Or.inr (Subtype.ext he)
    · exact Or.inl (Subtype.ext he)
    · exact False.elim (hcross y hy hry.ne.symm j.val he had)
  have cut := benzenoid_erase_triangle_tip T hT u v w hry.symm hrx hxy honly
  let U := insert x (insert r E)
  have heq : T.erase u.val=U := by
    ext z
    change z∈(insert y (insert x (insert r E))).erase y ↔ z∈insert x (insert r E)
    by_cases h : z=y
    · subst z; simp [hxy.ne.symm,hry.ne.symm,hyE]
    · simp [h]
  rw [heq] at cut
  let u' : ↑(U : Set Cell) := ⟨x,by simp [U]⟩
  let v' : ↑(U : Set Cell) := ⟨r,by simp [U]⟩
  have hdeg : (cellGraph.induce (U : Set Cell)).degree u'=1 := by
    apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
    refine ⟨v',hrx.symm,?_⟩
    intro j h
    have had : cellGraph.Adj x j.val := h
    have hm : j.val=x∨j.val=r∨j.val∈E := by simpa [U] using j.property
    rcases hm with he|he|he
    · exact False.elim (had.ne he.symm)
    · exact Subtype.ext he
    · exact False.elim (hcross x hx hrx.ne.symm j.val he had)
  have last := benzenoid_erase_dual_leaf U cut u' hdeg
  have heq' : U.erase u'.val=insert r E := by
    ext z
    change z∈(insert x (insert r E)).erase x ↔ z∈insert r E
    by_cases h : z=x
    · subst z; simp [hrx.ne.symm,hxE]
    · simp [h]
  rwa [heq'] at last

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidSeparated (figureEightAdj)
open scoped SimpleGraph BigOperators

/-- The actual left three-sector layout: the central sector is an
original one-interior body, the other two are original catacondensed
bodies, all with genuine original inter-sector incidence. -/
structure SharedClusterLayout (H : Finset Cell) (a b : ℤ) (k : Fin 3) where
  p : SharedCase.SectorPartition (coreCells (leftA a b k) (leftB a b k) true) H
  rightInside : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k)
  hBpart : ∀ i,IsBenzenoid (p.part i)
  hRightUnique : ∀ w : Vertex,cellsOf w⊆p.part (sharedIndex k)→w=sharedRight a b k
  hOuterCata : ∀ i,i≠sharedIndex k→∀ w∈verts (p.part i),(cellsOf w∩p.part i).card≤2

theorem actual_shared_cluster_layout (H : Finset Cell) (a b : ℤ) (k : Fin 3)
    (hB : IsBenzenoid H)
    (hu : cellsOf (sharedLeft a b k)⊆H) (hv : cellsOf (sharedRight a b k)⊆H)
    (huniq : ∀ w : Vertex,cellsOf w⊆H→w=sharedLeft a b k∨w=sharedRight a b k) :
    Nonempty (SharedClusterLayout H a b k) := by
  classical
  let core := coreCells (leftA a b k) (leftB a b k) true
  let base := sharedBase a b k
  have g := shared_figure_eight_graft_order H hB a b k hu hv huniq
  obtain ⟨p⟩ := cluster_partition_of_graft base core (Finset.univ.image (sharedCore a b k)) H
    (sharedBase_root a b k) (sharedBase_cover a b k)
    (sharedBase_disj a b k) (sharedBase_cross a b k) g
  have hpeel (i : Fin 3) : Peelable (p.part i) (core i) := by
    by_cases hi : i=sharedIndex k
    · subst i
      have hg := p.graft (sharedIndex k)
      change GraftedCells (sharedBase a b k (sharedIndex k)) (p.part (sharedIndex k)) at hg
      rw [show sharedBase a b k (sharedIndex k)=cellsOf (sharedRight a b k) by simp [sharedBase],sharedCore_right] at hg
      have h := peelable_triangle_cluster (sharedCore a b k 0) (sharedCore a b k 3) (sharedCore a b k 4)
        (p.part (sharedIndex k)) ((sharedCore_adj a b k 0 3).mpr (by simp [figureEightAdj]))
        ((sharedCore_adj a b k 0 4).mpr (by simp [figureEightAdj]))
        ((sharedCore_adj a b k 3 4).mpr (by simp [figureEightAdj])) hg
      change Peelable (p.part (sharedIndex k)) (coreCells (leftA a b k) (leftB a b k) true (sharedIndex k))
      rw [sharedIndex_root]
      have he : sharedCore a b k 0=(a,b) := by fin_cases k <;> rfl
      rw [he] at h
      exact h
    · have hg := p.graft i
      change GraftedCells (sharedBase a b k i) (p.part i) at hg
      simp only [sharedBase,if_neg hi] at hg
      intro E hdisj hcross hB'
      exact peel_graft_branch (core i) (p.part i) E hg hdisj hcross hB'
  have hBpart := cluster_sectors_benzenoid base core H p hB hpeel (coreCells_adj _ _ _)
  let p' : SharedCase.SectorPartition core H :=
    ⟨p.part,p.root_mem,p.cover,p.disj,p.cross⟩
  have hright : cellsOf (sharedRight a b k)⊆p.part (sharedIndex k) := by
    have h := core_subset_of_grafted (p.graft (sharedIndex k))
    simpa [base,sharedBase] using h
  have left_not_inside (i : Fin 3) : ¬cellsOf (sharedLeft a b k)⊆p.part i := by
    intro h
    obtain ⟨j,hji⟩ := exists_ne i
    have hj : core j∈cellsOf (sharedLeft a b k) := by
      rw [sharedLeft_coords,←coreCells_image]
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    exact Finset.disjoint_left.mp (p.disj i j hji.symm) (h hj) (p.root_mem j)
  have right_not_outer (i : Fin 3) (hi : i≠sharedIndex k) :
      ¬cellsOf (sharedRight a b k)⊆p.part i := by
    intro h
    obtain ⟨z,hz⟩ : (cellsOf (sharedRight a b k)).Nonempty := Finset.card_pos.mp (by rw [cells_card];norm_num)
    exact Finset.disjoint_left.mp (p.disj i (sharedIndex k) hi) (h hz) (hright hz)
  refine ⟨⟨p',hright,hBpart,?_,?_⟩⟩
  · intro w hw
    have hh := huniq w (fun z hz=>(p.cover z).mpr ⟨sharedIndex k,hw hz⟩)
    rcases hh with h|h
    · exact False.elim (left_not_inside (sharedIndex k) (h ▸ hw))
    · exact h
  · intro i hi w hw
    change (cellsOf w∩p.part i).card≤2
    by_contra hn
    have hcard : (cellsOf w∩p.part i).card=3 := by
      have hc := Finset.card_le_card (Finset.inter_subset_left :
        cellsOf w∩p.part i⊆cellsOf w)
      rw [cells_card] at hc
      omega
    have he : cellsOf w∩p.part i=cellsOf w := by
      apply Finset.eq_of_subset_of_card_le Finset.inter_subset_left
      rw [hcard,cells_card]
    have hsub : cellsOf w⊆p.part i := Finset.inter_eq_left.mp he
    have hh := huniq w (fun z hz=>(p.cover z).mpr ⟨i,hsub hz⟩)
    rcases hh with h|h
    · exact left_not_inside i (h ▸ hsub)
    · exact right_not_outer i hi (h ▸ hsub)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase
open Astra2.BenzenoidOneInterior.Geometry.FluxHex

open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

lemma phaseZ_zero (u v : Vertex) : phaseZ (fun _ _=>0) u v=1 := by simp [phaseZ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.SharedCase

end












section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/- Genuine original physical lattice automorphisms, with both exact
cell and physical vertex maps. -/
namespace TripleLattice

def swapCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (c.2, c.1)
  invFun c := (c.2, c.1)
  left_inv c := by rcases c with ⟨a, b⟩; rfl
  right_inv c := by rcases c with ⟨a, b⟩; rfl

def swapVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (v.2.1, v.1, v.2.2)
  invFun v := (v.2.1, v.1, v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; rfl
  right_inv v := by rcases v with ⟨a, b, s⟩; rfl

def shearCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1 - c.2, c.2)
  invFun c := (1 - c.1 - c.2, c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp <;> omega
  right_inv c := by rcases c with ⟨a, b⟩; simp <;> omega

def shearVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  invFun v := if v.2.2 then (-v.1 - v.2.1, v.2.1, true) else (-1 - v.1 - v.2.1, v.2.1, false)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp <;> omega

def flipCell : Equiv.Perm (ℤ × ℤ) where
  toFun c := (1 - c.1, 1 - c.2)
  invFun c := (1 - c.1, 1 - c.2)
  left_inv c := by rcases c with ⟨a, b⟩; simp
  right_inv c := by rcases c with ⟨a, b⟩; simp

def flipVert : Equiv.Perm (ℤ × ℤ × Bool) where
  toFun v := (-v.1, -v.2.1, !v.2.2)
  invFun v := (-v.1, -v.2.1, !v.2.2)
  left_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp
  right_inv v := by rcases v with ⟨a, b, s⟩; cases s <;> simp

lemma cellsOf_swap (u : ℤ × ℤ × Bool) :
    cellsOf (swapVert u) = (cellsOf u).image swapCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, swapVert, swapCell] <;> tauto

lemma cellsOf_shear (u : ℤ × ℤ × Bool) :
    cellsOf (shearVert u) = (cellsOf u).image shearCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, shearVert, shearCell] <;> omega

lemma cellsOf_flip (u : ℤ × ℤ × Bool) :
    cellsOf (flipVert u) = (cellsOf u).image flipCell := by
  rcases u with ⟨a, b, s⟩; cases s <;> ext ⟨x, y⟩ <;> simp [cellsOf, flipVert, flipCell] <;> omega

lemma cellAdj_swap (c d : ℤ × ℤ) : cellAdj (swapCell c) (swapCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, swapCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_shear (c d : ℤ × ℤ) : cellAdj (shearCell c) (shearCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, shearCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega

lemma cellAdj_flip (c d : ℤ × ℤ) : cellAdj (flipCell c) (flipCell d) ↔ cellAdj c d := by
  rcases c with ⟨a, b⟩; rcases d with ⟨x, y⟩
  simp only [cellAdj, flipCell, Equiv.coe_fn_mk, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk_sub_mk, Prod.mk.injEq]
  omega





structure Auto where
  cell : Equiv.Perm Cell
  vert : Equiv.Perm Vertex
  cells (v : Vertex) : cellsOf (vert v) = (cellsOf v).image cell
  adjacent (c d : Cell) : cellAdj (cell c) (cell d) ↔ cellAdj c d

def ident : Auto := ⟨Equiv.refl _,Equiv.refl _,by simp,by simp⟩
def swap : Auto := ⟨swapCell,swapVert,cellsOf_swap,cellAdj_swap⟩
def shear : Auto := ⟨shearCell,shearVert,cellsOf_shear,cellAdj_shear⟩
def flip : Auto := ⟨flipCell,flipVert,cellsOf_flip,cellAdj_flip⟩

def Auto.trans (e f : Auto) : Auto where
  cell := e.cell.trans f.cell
  vert := e.vert.trans f.vert
  cells v := by
    change cellsOf (f.vert (e.vert v)) = (cellsOf v).image (f.cell ∘ e.cell)
    rw [f.cells,e.cells,Finset.image_image]
  adjacent c d := by
    change cellAdj (f.cell (e.cell c)) (f.cell (e.cell d)) ↔ cellAdj c d
    rw [f.adjacent,e.adjacent]

lemma Auto.mem_image_iff (e : Auto) (H : Finset Cell) (c : Cell) :
    e.cell c ∈ H.image e.cell ↔ c∈H := by
  simp [Finset.mem_image,e.cell.injective.eq_iff]

lemma Auto.vert_mem_image_iff (e : Auto) (C : Finset Vertex) (v : Vertex) :
    e.vert v ∈ C.image e.vert ↔ v∈C := by
  simp [Finset.mem_image,e.vert.injective.eq_iff]

lemma Auto.full_iff (e : Auto) (H : Finset Cell) (v : Vertex) :
    cellsOf (e.vert v)⊆H.image e.cell ↔ cellsOf v⊆H := by
  rw [e.cells]
  constructor
  · intro h c hc
    exact (e.mem_image_iff H c).mp (h (Finset.mem_image_of_mem _ hc))
  · intro h c hc
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem _ (h hd)

lemma Auto.inter_card (e : Auto) (u v : Vertex) :
    (cellsOf (e.vert u)∩cellsOf (e.vert v)).card=(cellsOf u∩cellsOf v).card := by
  rw [e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective,Finset.card_image_of_injective _ e.cell.injective]

lemma Auto.lace_iff (e : Auto) (u v : Vertex) :
    lace (e.vert u) (e.vert v) ↔ lace u v := by
  simp only [lace,e.vert.injective.ne_iff,e.inter_card]

lemma Auto.edge_iff (e : Auto) (H : Finset Cell) (u v : Vertex) :
    IsEdge (H.image e.cell) (e.vert u) (e.vert v) ↔ IsEdge H u v := by
  unfold IsEdge
  rw [e.inter_card,e.vert.injective.ne_iff,e.cells,e.cells,←Finset.image_inter _ _ e.cell.injective]
  constructor
  · rintro ⟨hne,hcard,c,hc,hH⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨hne,hcard,d,hd,(e.mem_image_iff H d).mp hH⟩
  · rintro ⟨hne,hcard,c,hc,hH⟩
    exact ⟨hne,hcard,e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hH⟩

lemma Auto.verts_iff (e : Auto) (H : Finset Cell) (u : Vertex) :
    e.vert u∈verts (H.image e.cell) ↔ u∈verts H := by
  rw [vert_iff,vert_iff,e.cells]
  constructor
  · rintro ⟨c,hc,hu⟩
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hc
    exact ⟨d,hd,(e.mem_image_iff (cellsOf u) d).mp hu⟩
  · rintro ⟨c,hc,hu⟩
    exact ⟨e.cell c,Finset.mem_image_of_mem _ hc,Finset.mem_image_of_mem _ hu⟩

end TripleLattice
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

def Auto.phase (e : Auto) (θ : Vertex → Vertex→ℝ) : Vertex → Vertex→ℝ :=
  fun u v=>θ (e.vert.symm u) (e.vert.symm v)

def Auto.diag (e : Auto) (r : Vertex→ℝ) : Vertex→ℝ :=
  fun u=>r (e.vert.symm u)

noncomputable def Auto.vertexEquiv (e : Auto) (H : Finset Cell) : (verts H)≃(verts (H.image e.cell)) where
  toFun u:=⟨e.vert u.val,(e.verts_iff H u.val).mpr u.property⟩
  invFun v:=⟨e.vert.symm v.val,(e.verts_iff H _).mp (by simpa using v.property)⟩
  left_inv u:=Subtype.ext (by simp)
  right_inv v:=Subtype.ext (by simp)

theorem Auto.loadedShift_reindex (e : Auto) (H : Finset Cell)
    (θ : Vertex → Vertex→ℝ) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val : verts (H.image e.cell) → Vertex) t).submatrix (e.vertexEquiv H) (e.vertexEquiv H) =
      loadedShift H θ W r (Subtype.val : verts H → Vertex) t := by
  classical
  rw [loadedShift_as_weighted,loadedShift_as_weighted]
  ext u v
  have he (z : verts H) : (e.vertexEquiv H z).val=e.vert z.val := rfl
  simp only [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,he,
    (e.vertexEquiv H).injective.eq_iff,Auto.phase,Auto.diag,phaseZ,Equiv.symm_apply_apply,e.edge_iff]

lemma Auto.det_loadedShift (e : Auto) (H : Finset Cell)
    (θ : Vertex → Vertex→ℝ) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (t : ℝ) :
    (loadedShift (H.image e.cell) (e.phase θ) (e.phase W) (e.diag r)
      (Subtype.val : verts (H.image e.cell) → Vertex) t).det =
      (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det := by
  rw [←Matrix.det_submatrix_equiv_self (e.vertexEquiv H),e.loadedShift_reindex]

lemma terminal_index_of_lace (a b : ℤ) (s : Bool) (w : Vertex) (h : lace (a,b,s) w) :
    ∃ k : Fin 3,terminal a b s k = w := by
  cases s
  · rcases (lace_down a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rcases (lace_up a b w).mp h with rfl|rfl|rfl
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨0,rfl⟩

lemma Auto.unloaded (e : Auto) (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ)
    (u : Vertex) (h : unloadedAt W r u) :
    unloadedAt (e.phase W) (e.diag r) (e.vert u) := by
  exact ⟨by simpa [Auto.diag] using h.1,fun v=>by simpa [Auto.phase] using h.2 (e.vert.symm v)⟩

theorem Auto.protected (e : Auto) {H : Finset Cell}
    (W : Vertex → Vertex→ℝ) (r : Vertex→ℝ) (h : coreProtected H W r) :
    coreProtected (H.image e.cell) (e.phase W) (e.diag r) := by
  intro a b s hf
  let v : Vertex := (a,b,s)
  let u := e.vert.symm v
  have hu : cellsOf u⊆H := (e.full_iff H u).mp (by simpa [u,v] using hf)
  have he : e.vert u = v := by simp [u]
  generalize hpre : u=w₀ at hu he
  obtain ⟨x,y,t⟩ := w₀
  obtain ⟨h0,h1⟩ := h x y t hu
  constructor
  · change unloadedAt (e.phase W) (e.diag r) v
    rw [←he]
    exact e.unloaded W r _ h0
  · intro j
    let w := terminal a b s j
    have hl : lace (e.vert (x,y,t)) (e.vert (e.vert.symm w)) := by
      rw [he,Equiv.apply_symm_apply]
      exact core_terminal_lace a b s j
    have hl' := (e.lace_iff _ _).mp hl
    obtain ⟨k,hk⟩:=terminal_index_of_lace x y t _ hl'
    have hw : e.vert (terminal x y t k)=w := by rw [hk,Equiv.apply_symm_apply]
    rw [←show e.vert (terminal x y t k)=terminal a b s j from hw]
    exact e.unloaded W r _ (h1 k)

theorem Auto.good_back (e : Auto) (H : Finset Cell)
    (hg : GoodLoadedBody (H.image e.cell)) : GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hn hwle r r' hr hrle hp hp' t ht
  have h := hg (e.phase θ) (fun u v=>hθ _ _) (e.phase W) (e.phase W')
    (fun u v=>hW _ _) (fun u v=>hW' _ _) (fun u v=>hn _ _) (fun u v=>hwle _ _)
    (e.diag r) (e.diag r') (fun u=>hr _) (fun u=>hrle _)
    (e.protected W r hp) (e.protected W' r' hp') t ht
  rw [show (fun _ _ : Vertex=> (0:ℝ))=e.phase (fun _ _=>0) from rfl,
    e.det_loadedShift,e.det_loadedShift] at h
  exact h

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- A set of full elementary triangles closed under adjacency across
a dual edge, regardless of component size or internal adjacency graph. -/
def closedFullCluster (H : Finset Cell) (C : Finset Vertex) : Prop :=
  (∀ v ∈ C,cellsOf v ⊆ H) ∧
  ∀ v ∈ C,∀ w : Vertex,cellsOf w ⊆ H → w ∉ C →
    (cellsOf v∩cellsOf w).card ≤ 1

/-- Every protected original star of a selected closed cluster is
disjoint from the protected star of an exterior full triangle.
A common terminal would be full itself, forcing an impossible
edge from the selected cluster to its complement. -/
theorem closed_cluster_one_star_disjoint (H : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C)
    (a b c d : ℤ) (s t : Bool)
    (ha : (a,b,s) ∈ C) (hb : cellsOf (c,d,t) ⊆ H) (hbc : (c,d,t) ∉ C) :
    ((a,b,s)≠(c,d,t) ∧ ∀ j,(a,b,s)≠terminal c d t j) ∧
      ∀ i,terminal a b s i≠(c,d,t) ∧ ∀ j,terminal a b s i≠terminal c d t j := by
  have hna : (a,b,s)≠(c,d,t) := fun h=>hbc (h ▸ ha)
  have hbnd := hC.2 (a,b,s) ha (c,d,t) hb hbc
  have hno : ¬lace (a,b,s) (c,d,t) := by
    intro h
    have hc := lace_shared_card_two h
    omega
  have hcenter (i : Fin 3) : terminal a b s i≠(c,d,t) := by
    intro eq
    exact hno (eq ▸ core_terminal_lace a b s i)
  have hrev (j : Fin 3) : (a,b,s)≠terminal c d t j := by
    intro eq
    have h := core_terminal_lace c d t j
    rw [←eq] at h
    exact hno (lace_symm h)
  refine ⟨⟨hna,hrev⟩,fun i=>⟨hcenter i,?_⟩⟩
  intro j eq
  let w := terminal a b s i
  have hla : lace (a,b,s) w := core_terminal_lace a b s i
  have hlb : lace (c,d,t) w := by
    rw [show w=terminal c d t j from eq]
    exact core_terminal_lace c d t j
  let A := cellsOf (a,b,s)∩cellsOf w
  let B := cellsOf (c,d,t)∩cellsOf w
  have hA : A.card=2 := lace_shared_card_two hla
  have hB : B.card=2 := lace_shared_card_two hlb
  have hw : cellsOf w⊆H :=
    Astra2.BenzenoidCoreCombinatorics.common_terminal_forces_full
      H (cellsOf (a,b,s)) (cellsOf (c,d,t)) (cellsOf w)
      (hC.1 (a,b,s) ha) hb hA hB hbnd (cells_card w)
  by_cases hm : w ∈ C
  · have H := hC.2 w hm (c,d,t) hb hbc
    rw [Finset.inter_comm] at H
    change B.card≤1 at H
    omega
  · have H := hC.2 (a,b,s) ha w hw hm
    change A.card≤1 at H
    omega

/-- Any smaller physical region which contains no selected cluster
center as a full triangle makes every selected center and its actual
terminal vertices safe for arbitrary outside load realization.
No internal degree or cardinality bound on the selected cluster. -/
theorem closed_cluster_stars_away (H S : Finset Cell) (C : Finset Vertex)
    (hC : closedFullCluster H C) (hsub : S⊆H)
    (hno : ∀ v∈C, ¬cellsOf v⊆S) :
    ∀ a b s,(a,b,s)∈C →
      awayFromCores S (a,b,s) ∧ ∀ j,awayFromCores S (terminal a b s j) := by
  intro a b s ha
  have H (c d : ℤ) (t : Bool) (hw : cellsOf (c,d,t)⊆S) :=
    closed_cluster_one_star_disjoint H C hC a b c d s t ha (hw.trans hsub)
      (fun h => hno (c,d,t) h hw)
  exact ⟨fun c d t hw=>(H c d t hw).1,fun j c d t hw=>(H c d t hw).2 j⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

                                                                     
                                                  
noncomputable def literalLoadedMatrix (H : Finset Cell) (θ W : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (t : ℝ) : Matrix (verts H) (verts H) ℂ :=
  fun i j=>(if i=j then (r i:ℂ)^2 else 0)+
    Complex.I*(t:ℂ)*(W i j:ℂ)*hamiltonian H θ i j

lemma literalLoadedMatrix_eq (H : Finset Cell) (θ W : Vertex → Vertex → ℝ)
    (r : Vertex → ℝ) (t : ℝ) :
    literalLoadedMatrix H θ W r t=loadedShift H θ W r (Subtype.val : verts H→Vertex) t := by
  ext i j
  simp [literalLoadedMatrix,loadedShift,weightedShift,loadedAdj,
    hamiltonian_eq_physicalAdj,Matrix.add_apply,Matrix.diagonal_apply,Matrix.smul_apply]
  <;> push_cast <;> ring

                                                                    
                                                                   
                                                                     
def GoodLoadedLiteral (H : Finset Cell) : Prop :=
  ∀ (θ W W' : Vertex→Vertex→ℝ) (r r' : Vertex→ℝ) (t : ℝ),
    (∀ u v,θ v u= -θ u v) →
    (∀ u v,W v u=W u v ∧ W' v u=W' u v ∧ 0≤W u v ∧ W u v≤W' u v) →
    (∀ u,1≤r u ∧ r u≤r' u) →
    (∀ u v,cellsOf u⊆H → (u=v ∨ (u≠v ∧ (cellsOf u∩cellsOf v).card=2)) →
      r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1) →
    0<t →
    let M (φ A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) : Matrix (verts H) (verts H) ℂ :=
      fun i j=>(if i=j then (R i:ℂ)^2 else 0)+
        Complex.I*(t:ℂ)*(A i j:ℂ)*hamiltonian H φ i j
    ‖(M θ W r).det‖≤‖(M (fun _ _=>0) W' r').det‖

theorem goodLoadedLiteral_from_original {H : Finset Cell} (h : GoodLoadedBody H) :
    GoodLoadedLiteral H := by
  intro θ W W' r r' t hθ hw hr hp ht
  change ‖(literalLoadedMatrix H θ W r t).det‖≤‖(literalLoadedMatrix H (fun _ _=>0) W' r' t).det‖
  rw [literalLoadedMatrix_eq,literalLoadedMatrix_eq]
  have hU (a b : ℤ) (s : Bool) (hc : cellsOf (a,b,s)⊆H) (v : Vertex)
      (hv : (a,b,s)=v∨lace (a,b,s) v) :
      unloadedAt W r v ∧ unloadedAt W' r' v := by
    obtain ⟨h1,h2,h3⟩ := hp (a,b,s) v hc hv
    exact ⟨⟨h1,fun z=>⟨(h3 z).1,((hw v z).1).trans (h3 z).1⟩⟩,
      ⟨h2,fun z=>⟨(h3 z).2,((hw v z).2.1).trans (h3 z).2⟩⟩⟩
  have hp0 : coreProtected H W r := by
    intro a b s hc
    exact ⟨(hU a b s hc _ (Or.inl rfl)).1,
      fun i=>(hU a b s hc _ (Or.inr (core_terminal_lace a b s i))).1⟩
  have hp1 : coreProtected H W' r' := by
    intro a b s hc
    exact ⟨(hU a b s hc _ (Or.inl rfl)).2,
      fun i=>(hU a b s hc _ (Or.inr (core_terminal_lace a b s i))).2⟩
  exact h θ hθ W W' (fun u v=>(hw u v).1) (fun u v=>(hw u v).2.1)
    (fun u v=>(hw u v).2.2.1) (fun u v=>(hw u v).2.2.2) r r'
    (fun u=>(hr u).1) (fun u=>(hr u).2) hp0 hp1 t ht

theorem goodLoadedLiteral_to_original {H : Finset Cell} (h : GoodLoadedLiteral H) :
    GoodLoadedBody H := by
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hU (u v : Vertex) (hu : cellsOf u⊆H) (hv : u=v∨lace u v) :
      unloadedAt W r v ∧ unloadedAt W' r' v := by
    obtain ⟨a,b,s⟩:=u
    rcases hv with rfl|hl
    · exact ⟨(hp a b s hu).1,(hp' a b s hu).1⟩
    · obtain ⟨j,e⟩:=TripleLattice.terminal_index_of_lace a b s v hl
      rw [←e]
      exact ⟨(hp a b s hu).2 j,(hp' a b s hu).2 j⟩
  have hP (u v : Vertex) (hu : cellsOf u⊆H)
      (hv : u=v∨(u≠v∧(cellsOf u∩cellsOf v).card=2)) :
      r v=1 ∧ r' v=1 ∧ ∀ z,W v z=1 ∧ W' v z=1 := by
    obtain ⟨h0,h1⟩:=hU u v hu hv
    exact ⟨h0.1,h1.1,fun z=>⟨(h0.2 z).1,(h1.2 z).1⟩⟩
  have Q := h θ W W' r r' t hθ
    (fun u v=>⟨hW u v,hW' u v,hn u v,hle u v⟩)
    (fun u=>⟨hr u,hrle u⟩) hP ht
  change ‖(literalLoadedMatrix H θ W r t).det‖≤‖(literalLoadedMatrix H (fun _ _=>0) W' r' t).det‖ at Q
  simpa only [literalLoadedMatrix_eq] using Q

                                                                 
                                                                       
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix BigOperators ComplexOrder

                                                                     
                                                                   
                                                     
noncomputable def centerTripleMatrix (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,Complex.I*(t:ℂ),0;
    Complex.I*(t:ℂ),1,Complex.I*(t:ℂ);
    0,Complex.I*(t:ℂ),1]

noncomputable def centerTripleInverse (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (1+2*(t:ℂ)^2)⁻¹ •
    !![1+(t:ℂ)^2,-Complex.I*(t:ℂ),-(t:ℂ)^2;
      -Complex.I*(t:ℂ),1,-Complex.I*(t:ℂ);
      -(t:ℂ)^2,-Complex.I*(t:ℂ),1+(t:ℂ)^2]

lemma centerTriple_denom_ne (t : ℝ) : (1+2*(t:ℂ)^2) ≠ 0 := by
  exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity)

theorem centerTriple_det (t : ℝ) :
    (centerTripleMatrix t).det = ((1+2*t^2:ℝ):ℂ) := by
  rw [centerTripleMatrix,Matrix.det_fin_three]
  simp
  push_cast
  ring_nf
  simp [Complex.I_sq]

theorem centerTriple_mul_inverse (t : ℝ) :
    centerTripleMatrix t*centerTripleInverse t=1 := by
  have hd' : (1+(t:ℂ)^2*2) ≠ 0 := by
    rw [mul_comm ((t:ℂ)^2) 2]
    exact centerTriple_denom_ne t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerTripleMatrix,centerTripleInverse,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_three] <;>
    field_simp [centerTriple_denom_ne t] <;> ring_nf <;>
    simp [Complex.I_sq,Complex.I_pow_four] <;>
    field_simp [centerTriple_denom_ne t,hd'] <;> ring

theorem centerTriple_inv (t : ℝ) :
    (centerTripleMatrix t)⁻¹=centerTripleInverse t := by
  have H := centerTriple_mul_inverse t
  have hd : IsUnit (centerTripleMatrix t).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*t^2:ℝ) ≠ 0 by positivity))
  calc
    _=(centerTripleMatrix t)⁻¹*1 := by simp
    _=(centerTripleMatrix t)⁻¹*(centerTripleMatrix t*centerTripleInverse t) := by rw [H]
    _=_ := Matrix.nonsing_inv_mul_cancel_left _ _ hd

                                                                     
                                                       
end Astra2.BenzenoidThreeAdjacent

end




section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

                                                                        
                                                                     
def straightNativePathCluster (a b : ℤ) : Finset Vertex :=
  {(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)}

end Astra2.BenzenoidOneInterior.Geometry.FluxHex.TripleLattice

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def straightPhysicalRoot (a b : ℤ) : Fin 6 → Cell := ![(a,b),(a,b+1),(a,b+2),(a+1,b),(a+1,b+1),(a+1,b+2)]
def straightPhysicalCenter (a b : ℤ) : Fin 4 → Vertex := ![(a,b,false),(a,b,true),(a,b+1,false),(a,b+1,true)]
def straightPhysicalPort (a b : ℤ) : Fin 6 → Vertex := ![(a-1,b,false),(a-1,b+1,false),(a,b-1,false),(a,b+2,true),(a+1,b,true),(a+1,b+1,true)]
def straightPhysicalEnds (i : Fin 6) : Fin 2 → Fin 6 := ![![0,2],![0,1],![1,3],![2,4],![4,5],![3,5]] i
def straightPhysicalPortCenter : Fin 6 → Fin 4 := ![1,3,1,2,0,2]
def straightPhysicalVertex (a b : ℤ) : Fin 6 ⊕ Fin 4 → Vertex :=
  Sum.elim (straightPhysicalPort a b) (straightPhysicalCenter a b)
def straightPhysicalCluster (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (straightPhysicalCenter a b)

lemma straightPhysicalCluster_native (a b : ℤ) :
    straightPhysicalCluster a b=TripleLattice.straightNativePathCluster a b := by
  ext v
  simp [straightPhysicalCluster,straightPhysicalCenter,TripleLattice.straightNativePathCluster,
    Fin.exists_fin_succ]
  constructor <;> intro h <;> rcases h with h|h|h|h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr (Or.inl h.symm))
  · exact Or.inr (Or.inr (Or.inr h.symm))

lemma straightPhysicalRoot_image (a b : ℤ) :
    Finset.univ.image (straightPhysicalRoot a b) =
      cellsOf (a,b,false)∪cellsOf (a,b,true)∪cellsOf (a,b+1,false)∪cellsOf (a,b+1,true) := by
  ext z
  obtain ⟨i,j⟩ := z
  simp [straightPhysicalRoot,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysicalRoot_injective (a b : ℤ) : Function.Injective (straightPhysicalRoot a b) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [straightPhysicalRoot,Prod.mk.injEq] <;> omega

lemma straightPhysicalEnds_injective (i : Fin 6) : Function.Injective (straightPhysicalEnds i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [straightPhysicalEnds]

lemma straightPhysicalVertex_injective (a b : ℤ) : Function.Injective (straightPhysicalVertex a b) := by
  intro i j h
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalVertex,straightPhysicalPort,straightPhysicalCenter,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalPort_root_iff (a b : ℤ) (i j : Fin 6) :
    straightPhysicalRoot a b i ∈ cellsOf (straightPhysicalPort a b j) ↔
      j ∈ Finset.univ.image (straightPhysicalEnds i) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalRoot,straightPhysicalPort,straightPhysicalEnds,cellsOf,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysical_center_root_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    straightPhysicalRoot a b i ∈ cellsOf (straightPhysicalCenter a b j) ↔
      i ∈ ![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] j := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalRoot,straightPhysicalCenter,cellsOf,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalCenter_lace_iff (a b : ℤ) (i j : Fin 4) :
    lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      (i=0∧j=1)∨(i=1∧j=0)∨(i=0∧j=3)∨(i=3∧j=0)∨(i=2∧j=3)∨(i=3∧j=2) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalCenter,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalPort_center_lace_iff (a b : ℤ) (i : Fin 6) (j : Fin 4) :
    lace (straightPhysicalCenter a b j) (straightPhysicalPort a b i) ↔
      straightPhysicalPortCenter i=j := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalCenter,straightPhysicalPort,straightPhysicalPortCenter,
      lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalPort_is_center_terminal (a b : ℤ) (i : Fin 6) :
    ∃ j : Fin 3,straightPhysicalPort a b i=
      terminal (straightPhysicalCenter a b (straightPhysicalPortCenter i)).1
        (straightPhysicalCenter a b (straightPhysicalPortCenter i)).2.1
        (straightPhysicalCenter a b (straightPhysicalPortCenter i)).2.2 j := by
  fin_cases i <;>
    simp [straightPhysicalPort,straightPhysicalCenter,straightPhysicalPortCenter,terminal,
      Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_port_other_sector (i j : Fin 6) :
    ∃ k : Fin 6,k≠i ∧ j∈Finset.univ.image (straightPhysicalEnds k) := by
  fin_cases i <;> fin_cases j <;> decide

lemma straightPhysical_center_other_sector (i : Fin 6) (j : Fin 4) :
    ∃ k : Fin 6,k≠i ∧ k∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] j := by
  fin_cases i <;> fin_cases j <;> decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open FluxCycle Finset
lemma straightPhysical_center_full {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (j : Fin 4) :
    cellsOf (straightPhysicalCenter a b j)⊆H :=
  hC.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

lemma straightPhysical_no_full_port {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (j : Fin 6) :
    ¬cellsOf (straightPhysicalPort a b j)⊆H := by
  intro hf
  let k := straightPhysicalPortCenter j
  have hno : straightPhysicalPort a b j ∉ straightPhysicalCluster a b := by
    intro hm
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hm
    have H := straightPhysicalVertex_injective a b
      (show straightPhysicalVertex a b (Sum.inr i)=straightPhysicalVertex a b (Sum.inl j) from hi)
    cases H
  have hCk : straightPhysicalCenter a b k∈straightPhysicalCluster a b :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hl := (straightPhysicalPort_center_lace_iff a b j k).mpr rfl
  have hcard := lace_shared_card_two hl
  have H := hC.2 _ hCk _ hf hno
  omega

lemma straightPhysical_root_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    straightPhysicalRoot a b i∈H := by
  have hm := Finset.mem_image_of_mem (straightPhysicalRoot a b) (Finset.mem_univ i)
  rw [straightPhysicalRoot_image] at hm
  have h0 := straightPhysical_center_full hC 0
  have h1 := straightPhysical_center_full hC 1
  have h2 := straightPhysical_center_full hC 2
  have h3 := straightPhysical_center_full hC 3
  exact Finset.union_subset (Finset.union_subset (Finset.union_subset h0 h1) h2) h3 hm

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def straightPhysicalPathOrder : Fin 6 → Fin 6 := ![0,1,2,5,4,3]
def straightPhysicalPathInv : Fin 6 → Fin 6 := ![0,1,2,5,4,3]
lemma straightPhysicalPathOrder_inv (i : Fin 6) :
    straightPhysicalPathOrder (straightPhysicalPathInv i)=i := by fin_cases i <;> rfl
lemma straightPhysicalPathInv_order (i : Fin 6) :
    straightPhysicalPathInv (straightPhysicalPathOrder i)=i := by fin_cases i <;> rfl
def straightPhysicalCycleRoot (a b : ℤ) (i : Fin 6) : Cell :=
  straightPhysicalRoot a b (straightPhysicalPathOrder i)
lemma straightPhysicalCycleRoot_injective (a b : ℤ) :
    Function.Injective (straightPhysicalCycleRoot a b) := by
  intro i j h
  have H := straightPhysicalRoot_injective a b h
  simpa only [straightPhysicalPathInv_order] using congrArg straightPhysicalPathInv H
lemma straightPhysicalCycleRoot_mem {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    straightPhysicalCycleRoot a b i∈H :=
  straightPhysical_root_mem hC _
lemma straightPhysical_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (straightPhysicalRoot a b i) d := by
  let j := straightPhysicalEnds i 0
  have hj : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b j) :=
    (straightPhysicalPort_root_iff a b i j).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨d,hd,hout⟩ := Finset.not_subset.mp (straightPhysical_no_full_port hC j)
  exact ⟨d,hout,sector_cells_adj hj hd (fun e=>hout (e ▸ straightPhysical_root_mem hC i))⟩
lemma straightPhysical_cycle_root_outside_neighbor (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) :
    ∃ d : Cell,d∉H ∧ cellGraph.Adj (straightPhysicalCycleRoot a b i) d :=
  straightPhysical_root_outside_neighbor H a b hC _
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Finset
open scoped SimpleGraph BigOperators
theorem straight_physical_outer_cycle_zero (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b))
    {u : Cell} (p : cellGraph.Walk u u) (hp : p.IsCycle)
    (hsup : ∀ w : Cell,w∈p.support → w∈H)
    (h05 : flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 5)=0)
    (h14 : flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 4)=0)
    (h15 : flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 5)=0)
    (h24 : flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 4)=0)
    : ∀ i : Fin 5,flag p (straightPhysicalCycleRoot a b i.castSucc) (straightPhysicalCycleRoot a b i.succ)=0 := by
  classical
  have flagH (x y : Cell) (h : flag p x y≠0) : x∈H ∧ y∈H := by
    have e := (flag_nonzero p x y).mp h
    exact ⟨hsup x (p.mem_support_of_adj_toSubgraph e), hsup y (p.mem_support_of_adj_toSubgraph e.symm)⟩
  let h (a b:ℤ) := flag p (a,b) (a+1,b)
  let v (a b:ℤ) := flag p (a,b) (a,b+1)
  let d (a b:ℤ) := flag p (a+1,b) (a,b+1)
  have heven (a b : ℤ) :
      h a b+h (a-1) b+v a b+v a (b-1)+d (a-1) b+d a (b-1)=0 := by
    let N : Finset Cell := {(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)}
    have hN (y : Cell) (hy : cellGraph.Adj (a,b) y) : y∈N := by
      rcases y with ⟨i,j⟩
      rcases (grid_neighbors a b i j).mp hy with e|e|e|e|e|e <;> rw [e] <;> simp [N]
    have e := cycle_neighbor_parity p hp (a,b) N hN
    change (∑ y∈({(a+1,b),(a-1,b),(a,b+1),(a,b-1),(a-1,b+1),(a+1,b-1)} : Finset Cell),
      flag p (a,b) y)=0 at e
    rw [grid_sum_neighbors] at e
    unfold h v d
    simp only [sub_add_cancel]
    rw [flag_symm p (a-1,b) (a,b), flag_symm p (a,b-1) (a,b),
      flag_symm p (a+1,b-1) (a,b)]
    exact e
  obtain ⟨U,D,eH,eV,eD,Uout,Dout⟩ :=
    finite_triangle_fill_support H hB h v d
      (fun a b => flagH (a,b) (a+1,b)) (fun a b => flagH (a,b) (a,b+1))
      (fun a b => flagH (a+1,b) (a,b+1)) heven
  have hport0 : D (a-1) b=0 := Dout _ _ (straightPhysical_no_full_port hC 0)
  have hport1 : D (a-1) (b+1)=0 := Dout _ _ (straightPhysical_no_full_port hC 1)
  have hport2 : D a (b-1)=0 := Dout _ _ (straightPhysical_no_full_port hC 2)
  have hport3 : U a (b+2)=0 := Uout _ _ (straightPhysical_no_full_port hC 3)
  have hport4 : U (a+1) b=0 := Uout _ _ (straightPhysical_no_full_port hC 4)
  have hport5 : U (a+1) (b+1)=0 := Uout _ _ (straightPhysical_no_full_port hC 5)
  have hf05 : U a b+D a (b-1)=flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 5) := by
    change U a b+D a (b-1)=flag p (a,b) ((a+1),b)
    simpa only [h,show a+1=(a+1) by omega,show b-1=(b-1) by omega] using eH a b
  have hsum05 : U a b+D a (b-1)=0 := hf05.trans h05
  have hf14 : U a (b+1)+D a b=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 4) := by
    change U a (b+1)+D a b=flag p (a,(b+1)) ((a+1),(b+1))
    simpa only [h,show a+1=(a+1) by omega,show (b+1)-1=b by omega] using eH a (b+1)
  have hsum14 : U a (b+1)+D a b=0 := hf14.trans h14
  have hf15 : U a b+D a b=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 5) := by
    change U a b+D a b=flag p (a,(b+1)) ((a+1),b)
    rw [flag_symm p (a,(b+1)) ((a+1),b)]
    simpa only [d,show a+1=(a+1) by omega,show b+1=(b+1) by omega] using eD a b
  have hsum15 : U a b+D a b=0 := hf15.trans h15
  have hf24 : U a (b+1)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 4) := by
    change U a (b+1)+D a (b+1)=flag p (a,(b+2)) ((a+1),(b+1))
    rw [flag_symm p (a,(b+2)) ((a+1),(b+1))]
    simpa only [d,show a+1=(a+1) by omega,show (b+1)+1=(b+2) by omega] using eD a (b+1)
  have hsum24 : U a (b+1)+D a (b+1)=0 := hf24.trans h24
  have hf01 : U a b+D (a-1) b=flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 1) := by
    change U a b+D (a-1) b=flag p (a,b) (a,(b+1))
    simpa only [v,show b+1=(b+1) by omega,show a-1=(a-1) by omega] using eV a b
  have hf12 : U a (b+1)+D (a-1) (b+1)=flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 2) := by
    change U a (b+1)+D (a-1) (b+1)=flag p (a,(b+1)) (a,(b+2))
    simpa only [v,show (b+1)+1=(b+2) by omega,show a-1=(a-1) by omega] using eV a (b+1)
  have hf23 : U a (b+2)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 3) := by
    change U a (b+2)+D a (b+1)=flag p (a,(b+2)) ((a+1),(b+2))
    simpa only [h,show a+1=(a+1) by omega,show (b+2)-1=(b+1) by omega] using eH a (b+2)
  have hf34 : U (a+1) (b+1)+D a (b+1)=flag p (straightPhysicalCycleRoot a b 3) (straightPhysicalCycleRoot a b 4) := by
    change U (a+1) (b+1)+D a (b+1)=flag p ((a+1),(b+2)) ((a+1),(b+1))
    rw [flag_symm p ((a+1),(b+2)) ((a+1),(b+1))]
    simpa only [v,show (b+1)+1=(b+2) by omega,show (a+1)-1=a by omega] using eV (a+1) (b+1)
  have hf45 : U (a+1) b+D a b=flag p (straightPhysicalCycleRoot a b 4) (straightPhysicalCycleRoot a b 5) := by
    change U (a+1) b+D a b=flag p ((a+1),(b+1)) ((a+1),b)
    rw [flag_symm p ((a+1),(b+1)) ((a+1),b)]
    simpa only [v,show b+1=(b+1) by omega,show (a+1)-1=a by omega] using eV (a+1) b
  have hcore1 : U a b=0 := by
    simpa only [hport2,zero_add,add_zero] using hsum05
  have hcore0 : D a b=0 := by
    simpa only [hcore1,zero_add,add_zero] using hsum15
  have hcore3 : U a (b+1)=0 := by
    simpa only [hcore0,zero_add,add_zero] using hsum14
  have hcore2 : D a (b+1)=0 := by
    simpa only [hcore3,zero_add,add_zero] using hsum24
  intro i
  fin_cases i
  · change flag p (straightPhysicalCycleRoot a b 0) (straightPhysicalCycleRoot a b 1)=0
    simpa only [hcore1,hport0,zero_add,add_zero] using hf01.symm
  · change flag p (straightPhysicalCycleRoot a b 1) (straightPhysicalCycleRoot a b 2)=0
    simpa only [hcore3,hport1,zero_add,add_zero] using hf12.symm
  · change flag p (straightPhysicalCycleRoot a b 2) (straightPhysicalCycleRoot a b 3)=0
    simpa only [hcore2,hport3,zero_add,add_zero] using hf23.symm
  · change flag p (straightPhysicalCycleRoot a b 3) (straightPhysicalCycleRoot a b 4)=0
    simpa only [hcore2,hport5,zero_add,add_zero] using hf34.symm
  · change flag p (straightPhysicalCycleRoot a b 4) (straightPhysicalCycleRoot a b 5)=0
    simpa only [hcore0,hport4,zero_add,add_zero] using hf45.symm
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidSeparated
open scoped SimpleGraph

/-- Root-supported deletion preserves connectedness whenever the
retained genuine root edges connect all roots, regardless of shape. -/
theorem connected_delete_root_edges_of_reachable {V : Type*} {n : ℕ}
    (G : SimpleGraph V) (hG : G.Connected) (r : Fin n→V) (k : Fin n)
    (E : Set (Sym2 V))
    (hcut : ∀ x y : V,s(x,y)∈E→∃ i j : Fin n,x=r i∧y=r j)
    (hroot : ∀ i : Fin n,(G.deleteEdges E).Reachable (r i) (r k)) :
    (G.deleteEdges E).Connected := by
  classical
  let T := G.deleteEdges E
  have step (x y : V) (h : G.Adj x y) : T.Reachable x y := by
    by_cases hc : s(x,y)∈E
    · obtain ⟨i,j,rfl,rfl⟩ := hcut x y hc
      exact (hroot i).trans (hroot j).symm
    · exact (SimpleGraph.deleteEdges_adj.mpr ⟨h,hc⟩ : T.Adj x y).reachable
  have lift {x y : V} (p : G.Walk x y) : T.Reachable x y := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h p ih => exact (step _ _ h).trans ih
  haveI := hG.nonempty
  refine ⟨fun x y=>?_⟩
  obtain ⟨p⟩ := hG x y
  exact lift p

/-- Cutting a path of five genuine bridges separates all six distinct
roots, without an acyclicity assumption on the ambient graph. -/
theorem bridge_path_six_cut_separates {V : Type*} (T : SimpleGraph V)
    (r : Fin 6 → V) (hr : Function.Injective r) (E : Set (Sym2 V))
    (hpath : ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ))
    (hbridge : ∀ i : Fin 5,T.IsBridge s(r i.castSucc,r i.succ))
    (hcut : ∀ i : Fin 5,s(r i.castSucc,r i.succ)∈E) :
    ∀ i j : Fin 6,i≠j→¬(T.deleteEdges E).Reachable (r i) (r j) := by
  classical
  let F := T.deleteEdges E
  let e (i : Fin 5) : Sym2 V := s(r i.castSucc,r i.succ)
  have he (i j : Fin 5) (h : i≠j) : e i≠e j := by
    intro eq
    change s(r i.castSucc,r i.succ)=s(r j.castSucc,r j.succ) at eq
    rw [Sym2.eq_iff] at eq
    rcases eq with ⟨eq,_⟩|⟨eq,eq'⟩
    · have h' := congrArg Fin.val (hr eq)
      exact h (Fin.ext h')
    · have h' := congrArg Fin.val (hr eq)
      have h'' := congrArg Fin.val (hr eq')
      simp only [Fin.val_castSucc,Fin.val_succ] at h' h''
      omega
  have hother (i j : Fin 5) (h : i≠j) :
      (T.deleteEdges {e i}).Reachable (r j.castSucc) (r j.succ) := by
    apply SimpleGraph.Adj.reachable
    exact SimpleGraph.deleteEdges_adj.mpr ⟨hpath j,by simpa [e] using (he j i h.symm)⟩
  have hle (i : Fin 5) : F≤T.deleteEdges {e i} :=
    T.deleteEdges_anti (Set.singleton_subset_iff.mpr (hcut i))
  have h01 : ¬F.Reachable (r 0) (r 1) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (hp.mono (hle 0))
  have h02 : ¬F.Reachable (r 0) (r 2) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) ((hp.mono (hle 0)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h03 : ¬F.Reachable (r 0) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (((hp.mono (hle 0)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h04 : ¬F.Reachable (r 0) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) ((((hp.mono (hle 0)).trans ((hother 0 3 (by decide : (0:Fin 5)≠3)).symm)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h05 : ¬F.Reachable (r 0) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 0)) (((((hp.mono (hle 0)).trans ((hother 0 4 (by decide : (0:Fin 5)≠4)).symm)).trans ((hother 0 3 (by decide : (0:Fin 5)≠3)).symm)).trans ((hother 0 2 (by decide : (0:Fin 5)≠2)).symm)).trans ((hother 0 1 (by decide : (0:Fin 5)≠1)).symm))
  have h12 : ¬F.Reachable (r 1) (r 2) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) (hp.mono (hle 1))
  have h13 : ¬F.Reachable (r 1) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) ((hp.mono (hle 1)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h14 : ¬F.Reachable (r 1) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) (((hp.mono (hle 1)).trans ((hother 1 3 (by decide : (1:Fin 5)≠3)).symm)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h15 : ¬F.Reachable (r 1) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 1)) ((((hp.mono (hle 1)).trans ((hother 1 4 (by decide : (1:Fin 5)≠4)).symm)).trans ((hother 1 3 (by decide : (1:Fin 5)≠3)).symm)).trans ((hother 1 2 (by decide : (1:Fin 5)≠2)).symm))
  have h23 : ¬F.Reachable (r 2) (r 3) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) (hp.mono (hle 2))
  have h24 : ¬F.Reachable (r 2) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) ((hp.mono (hle 2)).trans ((hother 2 3 (by decide : (2:Fin 5)≠3)).symm))
  have h25 : ¬F.Reachable (r 2) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 2)) (((hp.mono (hle 2)).trans ((hother 2 4 (by decide : (2:Fin 5)≠4)).symm)).trans ((hother 2 3 (by decide : (2:Fin 5)≠3)).symm))
  have h34 : ¬F.Reachable (r 3) (r 4) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 3)) (hp.mono (hle 3))
  have h35 : ¬F.Reachable (r 3) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 3)) ((hp.mono (hle 3)).trans ((hother 3 4 (by decide : (3:Fin 5)≠4)).symm))
  have h45 : ¬F.Reachable (r 4) (r 5) := by
    intro hp
    exact (SimpleGraph.isBridge_iff.mp (hbridge 4)) (hp.mono (hle 4))
  intro i j hij hp
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · exact h01 hp
  · exact h02 hp
  · exact h03 hp
  · exact h04 hp
  · exact h05 hp
  · exact h01 hp.symm
  · exact hij rfl
  · exact h12 hp
  · exact h13 hp
  · exact h14 hp
  · exact h15 hp
  · exact h02 hp.symm
  · exact h12 hp.symm
  · exact hij rfl
  · exact h23 hp
  · exact h24 hp
  · exact h25 hp
  · exact h03 hp.symm
  · exact h13 hp.symm
  · exact h23 hp.symm
  · exact hij rfl
  · exact h34 hp
  · exact h35 hp
  · exact h04 hp.symm
  · exact h14 hp.symm
  · exact h24 hp.symm
  · exact h34 hp.symm
  · exact hij rfl
  · exact h45 hp
  · exact h05 hp.symm
  · exact h15 hp.symm
  · exact h25 hp.symm
  · exact h35 hp.symm
  · exact h45 hp.symm
  · exact hij rfl

end Astra2.BenzenoidSeparated
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open FluxCycle Astra2.BenzenoidSeparated
open scoped SimpleGraph BigOperators

def selectedStraightPhysicalCycleRoot (H : Finset Cell) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i : Fin 6) : ↑(H : Set Cell) :=
  ⟨straightPhysicalCycleRoot a b i,straightPhysicalCycleRoot_mem hC i⟩

def straightPhysicalChordCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {s(r 0,r 5),s(r 1,r 4),s(r 1,r 5),s(r 2,r 4)}

def straightPhysicalPathCut {V : Type*} (r : Fin 6 → V) : Set (Sym2 V) :=
  {e | ∃ i : Fin 5,e=s(r i.castSucc,r i.succ)}

lemma straightPhysicalChordCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈straightPhysicalChordCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  have H' : s(x,y)=s(r 0,r 5)∨s(x,y)=s(r 1,r 4)∨s(x,y)=s(r 1,r 5)∨s(x,y)=s(r 2,r 4) := by
    simpa [straightPhysicalChordCut] using h
  rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
    rcases H' with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨0,5,ex,ey⟩
  · exact ⟨5,0,ex,ey⟩
  · exact ⟨1,4,ex,ey⟩
  · exact ⟨4,1,ex,ey⟩
  · exact ⟨1,5,ex,ey⟩
  · exact ⟨5,1,ex,ey⟩
  · exact ⟨2,4,ex,ey⟩
  · exact ⟨4,2,ex,ey⟩
lemma straightPhysicalPathCut_support {V : Type*} (r : Fin 6 → V) (x y : V)
    (h : s(x,y)∈straightPhysicalPathCut r) :
    ∃ i j : Fin 6,x=r i∧y=r j := by
  obtain ⟨i,e⟩ := h
  rw [Sym2.eq_iff] at e
  rcases e with ⟨ex,ey⟩|⟨ex,ey⟩
  · exact ⟨i.castSucc,i.succ,ex,ey⟩
  · exact ⟨i.succ,i.castSucc,ex,ey⟩

lemma straightPhysical_root_path_adj (a b : ℤ) (i : Fin 5) :
    cellGraph.Adj (straightPhysicalCycleRoot a b i.castSucc) (straightPhysicalCycleRoot a b i.succ) := by
  fin_cases i <;> simp [straightPhysicalCycleRoot,straightPhysicalPathOrder,straightPhysicalRoot,grid_neighbors,Prod.mk.injEq] <;> omega

/-- Deleting the four actual chord edges leaves a connected graph
with all five boundary path edges genuine bridges. -/
theorem straightPhysical_chord_deleted_bridges (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    let r := selectedStraightPhysicalCycleRoot H a b hC
    let T := (cellGraph.induce (H : Set Cell)).deleteEdges (straightPhysicalChordCut r)
    T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) := by
  classical
  dsimp only
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStraightPhysicalCycleRoot H a b hC
  let E := straightPhysicalChordCut r
  let T := G.deleteEdges E
  have hr : Function.Injective r := fun _ _ e=>straightPhysicalCycleRoot_injective a b (congrArg Subtype.val e)
  have heSupport := straightPhysicalChordCut_support r
  have hpath (i : Fin 5) : T.Adj (r i.castSucc) (r i.succ) := by
    apply SimpleGraph.deleteEdges_adj.mpr
    refine ⟨straightPhysical_root_path_adj a b i,?_⟩
    intro h
    have H' : s(r i.castSucc,r i.succ)=s(r 0,r 5)∨s(r i.castSucc,r i.succ)=s(r 1,r 4)∨s(r i.castSucc,r i.succ)=s(r 1,r 5)∨s(r i.castSucc,r i.succ)=s(r 2,r 4) := by
      simpa [E,straightPhysicalChordCut] using h
    rcases H' with H'|H'|H'|H' <;> rw [Sym2.eq_iff] at H' <;>
      rcases H' with ⟨e,e'⟩|⟨e,e'⟩ <;>
      have h := congrArg Fin.val (hr e) <;> have h' := congrArg Fin.val (hr e') <;>
      simp only [Fin.val_castSucc,Fin.val_succ] at h h' <;> omega
  have hroot (i : Fin 6) : T.Reachable (r i) (r 0) := by
    fin_cases i
    · exact SimpleGraph.Reachable.rfl
    · exact ((hpath 0).reachable.symm)
    · exact (((hpath 1).reachable.symm).trans ((hpath 0).reachable.symm))
    · exact ((((hpath 2).reachable.symm).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
    · exact (((((hpath 3).reachable.symm).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
    · exact ((((((hpath 4).reachable.symm).trans ((hpath 3).reachable.symm)).trans ((hpath 2).reachable.symm)).trans ((hpath 1).reachable.symm)).trans ((hpath 0).reachable.symm))
  have hconn : T.Connected := connected_delete_root_edges_of_reachable G hB.2.1 r 0 E heSupport hroot
  refine ⟨hconn,fun i=>⟨hpath i,?_⟩⟩
  apply (SimpleGraph.isBridge_iff_forall_cycle_notMem (T.mem_edgeSet.mpr (hpath i))).mpr
  intro u c hc he
  let φ : T →g cellGraph := ⟨Subtype.val, fun {_ _} h=>(SimpleGraph.deleteEdges_adj.mp h).1⟩
  let p := c.map φ
  have hp : p.IsCycle := (SimpleGraph.Walk.isCycle_map_iff_of_injective
    (f:=φ) (fun x y h=>Subtype.ext h)).mpr hc
  have hsup (w : Cell) (hw : w∈p.support) : w∈H := by
    change w∈(c.map φ).support at hw
    rw [SimpleGraph.Walk.support_map] at hw
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hmap (i j : Fin 6) :
      c.toSubgraph.Adj (r i) (r j) ↔
      p.toSubgraph.Adj (straightPhysicalCycleRoot a b i) (straightPhysicalCycleRoot a b j) := by
    change c.toSubgraph.Adj (r i) (r j) ↔
      (c.map φ).toSubgraph.Adj (φ (r i)) (φ (r j))
    rw [SimpleGraph.Walk.toSubgraph_map,SimpleGraph.Subgraph.map_adj]
    constructor
    · intro h; exact ⟨r i,r j,h,rfl,rfl⟩
    · rintro ⟨x,y,hxy,hx,hy⟩
      have ex : x=r i := Subtype.ext hx
      have ey : y=r j := Subtype.ext hy
      rwa [ex,ey] at hxy
  have hzero (i j : Fin 6) (hh : s(r i,r j)∈E) :
      flag p (straightPhysicalCycleRoot a b i) (straightPhysicalCycleRoot a b j)=0 := by
    by_contra hn
    have hc' := (hmap i j).mpr ((flag_nonzero p _ _).mp hn)
    exact (SimpleGraph.deleteEdges_adj.mp (c.toSubgraph.adj_sub hc')).2 hh
  have hn05 := hzero 0 5 (by simp [E,straightPhysicalChordCut])
  have hn14 := hzero 1 4 (by simp [E,straightPhysicalChordCut])
  have hn15 := hzero 1 5 (by simp [E,straightPhysicalChordCut])
  have hn24 := hzero 2 4 (by simp [E,straightPhysicalChordCut])
  have hflags := straight_physical_outer_cycle_zero H hB a b hC p hp hsup hn05 hn14 hn15 hn24 i
  have ha := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr he
  exact ((flag_nonzero p _ _).mpr ((hmap i.castSucc i.succ).mp ha)) hflags

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators
open Astra2.BenzenoidSeparated

/-- Removing the nine actual dual edges of a selected closed
four-center path separates the six physical roots into disjoint
nonempty connected, hole-free and strictly smaller original
benzenoids. Other full clusters may be arbitrarily large. -/
theorem straightPhysical_actual_cycle_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    ∃ p : RootedSectorPartitionAny (straightPhysicalCycleRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  classical
  let G := cellGraph.induce (H : Set Cell)
  let r := selectedStraightPhysicalCycleRoot H a b hC
  have hr : Function.Injective r := fun _ _ e=>straightPhysicalCycleRoot_injective a b (congrArg Subtype.val e)
  let E := straightPhysicalChordCut r
  let T := G.deleteEdges E
  let E' := straightPhysicalPathCut r
  let F := T.deleteEdges E'
  have hdata := straightPhysical_chord_deleted_bridges H hB a b hC
  change T.Connected ∧ ∀ i : Fin 5,T.Adj (r i.castSucc) (r i.succ) ∧ T.IsBridge s(r i.castSucc,r i.succ) at hdata
  obtain ⟨hconnT,hpath⟩ := hdata
  have hsSupp := straightPhysicalPathCut_support r
  have hE := straightPhysicalChordCut_support r
  have hsep := bridge_path_six_cut_separates T r hr E'
    (fun i=>(hpath i).1) (fun i=>(hpath i).2) (fun i=>⟨i,rfl⟩)
  have hcover := root_supported_cut_cover T hconnT r 0 E' hsSupp
  let part : Fin 6 → Finset Cell := fun i=>componentCells H F (r i)
  have hroot (i : Fin 6) : straightPhysicalCycleRoot a b i∈part i :=
    mem_componentCells.mpr ⟨(r i).property,SimpleGraph.Reachable.rfl⟩
  have hall (c : Cell) : c∈H↔∃ i,c∈part i := by
    constructor
    · intro hc
      obtain ⟨i,hi⟩ := hcover ⟨c,hc⟩
      exact ⟨i,mem_componentCells.mpr ⟨hc,hi⟩⟩
    · rintro ⟨i,hi⟩
      exact (mem_componentCells.mp hi).choose
  have hd (i j : Fin 6) (hne : i≠j) : Disjoint (part i) (part j) := by
    apply Finset.disjoint_left.mpr
    intro c hi hj
    obtain ⟨hc,hi⟩ := mem_componentCells.mp hi
    obtain ⟨hc',hj⟩ := mem_componentCells.mp hj
    exact hsep i j hne (hi.trans hj.symm)
  have hrootUnique (k : Fin 6) (c : Cell) (hc : c∈part k)
      (hm : ∃ l : Fin 6,c=straightPhysicalCycleRoot a b l) : c=straightPhysicalCycleRoot a b k := by
    obtain ⟨l,hl⟩ := hm
    have e : l=k := by
      by_contra hn
      exact Finset.disjoint_left.mp (hd l k hn) (hroot l) (hl ▸ hc)
    rw [hl,e]
  have hcross (i j : Fin 6) (hne : i≠j) (u : Cell) (hu' : u∈part i)
      (v : Cell) (hv' : v∈part j) (had : cellGraph.Adj u v) :
      u=straightPhysicalCycleRoot a b i ∧ v=straightPhysicalCycleRoot a b j := by
    obtain ⟨huH,huF⟩ := mem_componentCells.mp hu'
    obtain ⟨hvH,hvF⟩ := mem_componentCells.mp hv'
    let x : ↑(H : Set Cell) := ⟨u,huH⟩
    let y : ↑(H : Set Cell) := ⟨v,hvH⟩
    have hnr : ¬F.Reachable x y := fun h=>hsep i j hne (huF.trans (h.trans hvF.symm))
    have hb : ∃ k l : Fin 6,x=r k∧y=r l := by
      by_cases hc : s(x,y)∈E
      · exact hE x y hc
      · have ht : T.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨had,hc⟩
        by_cases hc' : s(x,y)∈E'
        · exact hsSupp x y hc'
        · exact False.elim (hnr (SimpleGraph.deleteEdges_adj.mpr ⟨ht,hc'⟩ : F.Adj x y).reachable)
    obtain ⟨k,l,ex,ey⟩ := hb
    exact ⟨hrootUnique i u hu' ⟨k,congrArg Subtype.val ex⟩,
      hrootUnique j v hv' ⟨l,congrArg Subtype.val ey⟩⟩
  let p : RootedSectorPartitionAny (straightPhysicalCycleRoot a b) H := ⟨part,hroot,hall,hd,hcross⟩
  have hle : F ≤ G := (T.deleteEdges_le _).trans (G.deleteEdges_le _)
  have hconn (i : Fin 6) : (cellGraph.induce (part i : Set Cell)).Connected :=
    componentCells_connected hle (r i)
  have hout (i : Fin 6) := straightPhysical_cycle_root_outside_neighbor H a b hC i
  refine ⟨p,?_⟩
  intro i
  have hsub : part i⊆H := fun c hc=>(hall c).mpr ⟨i,hc⟩
  refine ⟨rooted_partition_hole_free_general H hB part (straightPhysicalCycleRoot a b) hroot hall hd hconn hout i,?_⟩
  apply Finset.card_lt_card
  obtain ⟨j,hji⟩ := exists_ne i
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩
  intro e
  change part i=H at e
  have hm : straightPhysicalCycleRoot a b j∈H := (r j).property
  rw [←e] at hm
  exact Finset.disjoint_left.mp (hd j i hji) (hroot j) hm


/-- Reindex the resolved actual boundary path back to the exact original
physical sparse-matrix sector order. No sector or adjacency is dropped. -/
theorem straightPhysical_actual_root_partition (H : Finset Cell) (hB : IsBenzenoid H)
    (a b : ℤ) (hC : closedFullCluster H (straightPhysicalCluster a b)) :
    ∃ p : RootedSectorPartitionAny (straightPhysicalRoot a b) H,
      ∀ i,IsBenzenoid (p.part i) ∧ (p.part i).card<H.card := by
  obtain ⟨p,hp⟩ := straightPhysical_actual_cycle_partition H hB a b hC
  have invinj : Function.Injective straightPhysicalPathInv := by
    intro i j h
    simpa only [straightPhysicalPathOrder_inv] using congrArg straightPhysicalPathOrder h
  let q : RootedSectorPartitionAny (straightPhysicalRoot a b) H :=
    { part := p.part ∘ straightPhysicalPathInv
      root_mem := by
         intro i
         simpa [straightPhysicalCycleRoot,straightPhysicalPathOrder_inv] using p.root_mem (straightPhysicalPathInv i)
      cover := by
         intro c
         constructor
         · intro h
           obtain ⟨i,hi⟩ := (p.cover c).mp h
           refine ⟨straightPhysicalPathOrder i,?_⟩
           change c∈p.part (straightPhysicalPathInv (straightPhysicalPathOrder i))
           rwa [straightPhysicalPathInv_order]
         · rintro ⟨i,hi⟩
           exact (p.cover c).mpr ⟨straightPhysicalPathInv i,hi⟩
      disj := by
         intro i j hij
         exact p.disj _ _ (fun h=>hij (invinj h))
      cross := by
         intro i j hij u hu v hv had
         have H := p.cross (straightPhysicalPathInv i) (straightPhysicalPathInv j)
           (fun h=>hij (invinj h)) u hu v hv had
         simpa [straightPhysicalCycleRoot,straightPhysicalPathOrder_inv] using H }
  exact ⟨q,fun i=>hp (straightPhysicalPathInv i)⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

                                                                        
                                                                  
                   
def TripleLoadValid (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  if i=0∨i=1∨i=2 then S.PosSemidef else
    (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1

theorem triple_load_hermitianPart_psd (i : Fin 5) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : TripleLoadValid i S) : (S+Sᴴ).PosSemidef := by
  classical
  by_cases hi : i=0∨i=1∨i=2
  · have H : S.PosSemidef := by simpa [TripleLoadValid,hi] using hS
    rw [H.isHermitian.eq]
    exact H.add H
  · have H : (∀ j,0 ≤ S j j) ∧ star (S 1 0)= -S 0 1 := by
      simpa [TripleLoadValid,hi] using hS
    have h01 : star (S 0 1)= -S 1 0 := by
      have hh := congrArg star H.2
      have hh' : S 1 0= -star (S 0 1) := by simpa only [star_star,star_neg] using hh
      rw [hh',neg_neg]
    have hdiag (j : Fin 2) : star (S j j)=S j j := by
      rw [real_of_complex_nonneg _ (H.1 j)]
      simp [Complex.star_def]
    have he : S+Sᴴ=Matrix.diagonal (fun j=>S j j+S j j) := by
      ext j k
      fin_cases j <;> fin_cases k <;> simp [Matrix.add_apply,Matrix.conjTranspose_apply,
        Matrix.diagonal_apply,hdiag,H.2,h01]
    rw [he]
    exact Matrix.PosSemidef.diagonal (fun j=>add_nonneg (H.1 j) (H.1 j))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix
noncomputable def straightPhysicalExtendB {ι : Type*} (i : Fin 6) (B : Matrix ι (Fin 2) ℂ) :
    Matrix ι (Fin 6 ⊕ Fin 4) ℂ := fun u v=>match v with
    | .inl k=>if k=straightPhysicalEnds i 0 then B u 0 else if k=straightPhysicalEnds i 1 then B u 1 else 0
    | .inr _=>0

noncomputable def straightPhysicalExtendC {ι : Type*} (i : Fin 6) (C : Matrix (Fin 2) ι ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) ι ℂ := fun u v=>match u with
    | .inl k=>if k=straightPhysicalEnds i 0 then C 0 v else if k=straightPhysicalEnds i 1 then C 1 v else 0
    | .inr _=>0

def straightPhysicalTerminalLift (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ := fun u v=>
      if u=straightPhysicalEnds i 0 then
        if v=straightPhysicalEnds i 0 then S 0 0 else if v=straightPhysicalEnds i 1 then S 0 1 else 0
      else if u=straightPhysicalEnds i 1 then
        if v=straightPhysicalEnds i 0 then S 1 0 else if v=straightPhysicalEnds i 1 then S 1 1 else 0
      else 0

def straightPhysicalLiftSector (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ :=
  Matrix.fromBlocks (straightPhysicalTerminalLift i S) (0 : Matrix (Fin 6) (Fin 4) ℂ)
    (0 : Matrix (Fin 4) (Fin 6) ℂ) (0 : Matrix (Fin 4) (Fin 4) ℂ)

theorem straightPhysicalExtend_sector_mul {ι : Type*} [Fintype ι] (i : Fin 6)
    (B : Matrix ι (Fin 2) ℂ) (C : Matrix (Fin 2) ι ℂ) (P : Matrix ι ι ℂ) :
    straightPhysicalExtendC i C*P*straightPhysicalExtendB i B=straightPhysicalLiftSector i (C*P*B) := by
  have hne : straightPhysicalEnds i 1 ≠ straightPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (straightPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=straightPhysicalEnds i 0 <;> by_cases hu1 : u=straightPhysicalEnds i 1 <;>
      by_cases hv0 : v=straightPhysicalEnds i 0 <;> by_cases hv1 : v=straightPhysicalEnds i 1 <;>
      simp [straightPhysicalExtendC,straightPhysicalExtendB,straightPhysicalLiftSector,straightPhysicalTerminalLift,Matrix.mul_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [straightPhysicalExtendB,Matrix.mul_apply,straightPhysicalLiftSector]
  · simp [straightPhysicalExtendC,Matrix.mul_apply,straightPhysicalLiftSector]
  · simp [straightPhysicalExtendC,Matrix.mul_apply,straightPhysicalLiftSector]

lemma straightPhysicalLiftSector_neg (i : Fin 6) (S : Matrix (Fin 2) (Fin 2) ℂ) :
    straightPhysicalLiftSector i (-S) = -straightPhysicalLiftSector i S := by
  have hne : straightPhysicalEnds i 1 ≠ straightPhysicalEnds i 0 :=
    fun h => (by decide : (1 : Fin 2) ≠ 0) (straightPhysicalEnds_injective i h)
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · by_cases hu0 : u=straightPhysicalEnds i 0 <;> by_cases hu1 : u=straightPhysicalEnds i 1 <;>
      by_cases hv0 : v=straightPhysicalEnds i 0 <;> by_cases hv1 : v=straightPhysicalEnds i 1 <;>
      simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,Matrix.neg_apply,hu0,hu1,hv0,hv1,hne,Ne.symm hne]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]
  · simp [straightPhysicalLiftSector,Matrix.neg_apply]


end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def tripleListedCorner (c : Cell) (k : Fin 6) : Vertex :=
  ![(c.1,c.2,true),(c.1-1,c.2,true),(c.1,c.2-1,true),
    (c.1-1,c.2-1,false),(c.1-1,c.2,false),(c.1,c.2-1,false)] k

def tripleShiftVertex (a b : ℤ) (w : Vertex) : Vertex :=
  (a+w.1,b+w.2.1,w.2.2)

lemma tripleListedCorner_cover (c : Cell) (w : Vertex) (hw : c∈cellsOf w) :
    ∃ k : Fin 6,w=tripleListedCorner c k := by
  obtain ⟨x,y,s⟩:=w
  obtain ⟨i,j⟩:=c
  cases s <;> simp [cellsOf,Prod.mk.injEq] at hw
  · rcases hw with h|h|h
    · exact ⟨4,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨5,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨3,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
  · rcases hw with h|h|h
    · exact ⟨0,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨1,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩
    · exact ⟨2,by simp [tripleListedCorner,Prod.mk.injEq];omega⟩

lemma tripleShiftVertex_injective (a b : ℤ) : Function.Injective (tripleShiftVertex a b) := by
  intro u v h
  obtain ⟨x,y,s⟩:=u
  obtain ⟨i,j,t⟩:=v
  simp [tripleShiftVertex,Prod.mk.injEq] at h ⊢
  exact ⟨by omega,by omega,h.2.2⟩

                                                                                
                                                                        
                                                                             
end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysicalListedCorner_translate (a b : ℤ) (i : Fin 6) (k : Fin 6) :
    tripleListedCorner (straightPhysicalRoot a b i) k =
      tripleShiftVertex a b (tripleListedCorner (straightPhysicalRoot 0 0 i) k) := by
  fin_cases i <;> fin_cases k <;> simp [tripleListedCorner,straightPhysicalRoot,tripleShiftVertex,Prod.mk.injEq] <;> omega

lemma straightPhysicalVertex_translate (a b : ℤ) (k : Fin 6⊕Fin 4) :
    straightPhysicalVertex a b k = tripleShiftVertex a b (straightPhysicalVertex 0 0 k) := by
  rcases k with k|k <;> fin_cases k <;>
    simp [straightPhysicalVertex,straightPhysicalPort,straightPhysicalCenter,tripleShiftVertex,Prod.mk.injEq] <;> omega

                                                                                    
                                                                      
                                                                             
theorem straightPhysical_literal_corner_shared :
    ∀ (i j : Fin 6) (k l : Fin 6),i≠j →
      tripleListedCorner (straightPhysicalRoot 0 0 i) k = tripleListedCorner (straightPhysicalRoot 0 0 j) l →
      ∃ z : Fin 6⊕Fin 4,tripleListedCorner (straightPhysicalRoot 0 0 i) k=straightPhysicalVertex 0 0 z := by
  decide +kernel

                                                                    
                                                                 
theorem straightPhysical_root_shared_vertex (a b : ℤ) (i j : Fin 6) (hij : i≠j)
    (w : Vertex) (hi : straightPhysicalRoot a b i∈cellsOf w)
    (hj : straightPhysicalRoot a b j∈cellsOf w) :
    ∃ k : Fin 6⊕Fin 4,w=straightPhysicalVertex a b k := by
  obtain ⟨k,hk⟩:=tripleListedCorner_cover (straightPhysicalRoot a b i) w hi
  obtain ⟨l,hl⟩:=tripleListedCorner_cover (straightPhysicalRoot a b j) w hj
  rw [straightPhysicalListedCorner_translate] at hk hl
  have H := tripleShiftVertex_injective a b (hk.symm.trans hl)
  obtain ⟨z,hz⟩:=straightPhysical_literal_corner_shared i j k l hij H
  use z
  rw [hk,hz,←straightPhysicalVertex_translate]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_global_other_root (a b : ℤ) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    ∃ j : Fin 6,j≠i ∧ straightPhysicalRoot a b j∈cellsOf (straightPhysicalVertex a b k) := by
  rcases k with k|k
  · obtain ⟨j,hji,hj⟩ := straightPhysical_port_other_sector i k
    exact ⟨j,hji,(straightPhysicalPort_root_iff a b j k).mpr hj⟩
  · obtain ⟨j,hji,hj⟩ := straightPhysical_center_other_sector i k
    exact ⟨j,hji,(straightPhysical_center_root_iff a b j k).mpr hj⟩

theorem rootAny_straightPhysical_global_vertex_sector_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    straightPhysicalVertex a b k∈verts (p.part i) ↔
      straightPhysicalRoot a b i∈cellsOf (straightPhysicalVertex a b k) := by
  obtain ⟨j,hji,hj⟩ := straightPhysical_global_other_root a b i k
  have H' : straightPhysicalVertex a b k∈verts (p.part j) :=
    (vert_iff _ _).mpr ⟨_,p.root_mem j,hj⟩
  constructor
  · intro h
    have e : straightPhysicalVertex a b k∈verts (p.part i)∩verts (p.part j) :=
      Finset.mem_inter.mpr ⟨h,H'⟩
    rw [rootAny_sector_vertices_inter_general p i j hji.symm] at e
    exact (corner_iff _ _).mp (Finset.mem_inter.mp e).1
  · intro h
    exact (vert_iff _ _).mpr ⟨_,p.root_mem i,h⟩

theorem rootAny_straightPhysical_sector_interior_unique {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (w : Vertex)
    (hw : ∀ k,w≠straightPhysicalVertex a b k) (i j : Fin 6)
    (hi : w∈verts (p.part i)) (hj : w∈verts (p.part j)) : i=j := by
  by_contra hn
  have H' : w∈verts (p.part i)∩verts (p.part j) := Finset.mem_inter.mpr ⟨hi,hj⟩
  rw [rootAny_sector_vertices_inter_general p i j hn] at H'
  obtain ⟨k,hk⟩ := straightPhysical_root_shared_vertex a b i j hn w
    ((corner_iff _ _).mp (Finset.mem_inter.mp H').1) ((corner_iff _ _).mp (Finset.mem_inter.mp H').2)
  exact hw k hk

/-- No selected full cluster triangle can lie wholly in one rooted
smaller sector. This invokes only the actual root membership and the
literal center incidence, not the desired energy theorem. -/
theorem straightPhysical_sector_selected_center_not_full {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (k : Fin 4) :
    ¬cellsOf (straightPhysicalCenter a b k)⊆p.part i := by
  intro hfull
  obtain ⟨j,hji,hj⟩ := straightPhysical_center_other_sector i k
  have hr := (straightPhysical_center_root_iff a b j k).mpr hj
  exact Finset.disjoint_left.mp (p.disj j i hji) (p.root_mem j) (hfull hr)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def straightPhysicalSectorKind : Fin 6 → Fin 4 := ![1,3,2,2,3,1]
def straightPhysicalActive (i : Fin 6) : Prop := straightPhysicalSectorKind i≠0
def straightPhysicalNext (a b : ℤ) : Fin 6 → Fin 2 → Vertex := ![![(a-1,b,true),(a,b-1,true)],![(a-1,b+1,true),(a-1,b+1,true)],![(a-1,b+2,true),(a-1,b+2,false)],![(a+1,b-1,true),(a+1,b-1,false)],![(a+1,b,false),(a+1,b,false)],![(a,b+2,false),(a+1,b+1,false)]]
def straightPhysicalGlobalSet (a b : ℤ) : Finset Vertex :=
  Finset.univ.image (straightPhysicalVertex a b)

lemma straightPhysicalNext_root_mem (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) :
    straightPhysicalRoot a b i∈cellsOf (straightPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalRoot,cellsOf,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_injective (a b : ℤ) (i : Fin 6)
    (hi : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=2) :
    Function.Injective (straightPhysicalNext a b i) := by
  intro j k h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [straightPhysicalSectorKind,straightPhysicalNext,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_coincident (a b : ℤ) (i : Fin 6) (hi : straightPhysicalSectorKind i=3) :
    straightPhysicalNext a b i 0=straightPhysicalNext a b i 1 := by
  fin_cases i <;> simp_all [straightPhysicalSectorKind,straightPhysicalNext]

lemma straightPhysicalNext_color (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) :
    ((straightPhysicalNext a b i 0).2.2=(straightPhysicalNext a b i 1).2.2) ↔
      straightPhysicalSectorKind i≠2 := by
  fin_cases i <;> simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext]

lemma straightPhysicalNext_lace (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) :
    lace (straightPhysicalPort a b (straightPhysicalEnds i j)) (straightPhysicalNext a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalPort,
      straightPhysicalEnds,lace_up,lace_down,Prod.mk.injEq] <;> omega

lemma straightPhysicalNext_not_global (a b : ℤ) (i : Fin 6) (hi : straightPhysicalActive i)
    (j : Fin 2) (k : Fin 6⊕Fin 4) :
    straightPhysicalNext a b i j ≠ straightPhysicalVertex a b k := by
  rcases k with k|k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalVertex,
      straightPhysicalCenter,straightPhysicalPort,Prod.mk.injEq] <;> omega

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- This covers the actual inactive bent sector too: an exterior lace
would force the sector to be active, with the exact native next vertex. -/
lemma straightPhysicalNext_lace_unique (a b : ℤ) (i : Fin 6) (j : Fin 2) (w : Vertex)
    (hw : straightPhysicalRoot a b i∈cellsOf w)
    (hnot : ∀ k : Fin 6⊕Fin 4,w≠straightPhysicalVertex a b k)
    (hl : lace (straightPhysicalPort a b (straightPhysicalEnds i j)) w) :
    straightPhysicalActive i ∧ w=straightPhysicalNext a b i j := by
  obtain ⟨x,y,s⟩ := w
  have hn0 := hnot (.inr 0)
  have hn1 := hnot (.inr 1)
  have hn2 := hnot (.inr 2)
  have hn3 := hnot (.inr 3)
  have hp0 := hnot (.inl 0)
  have hp1 := hnot (.inl 1)
  have hp2 := hnot (.inl 2)
  have hp3 := hnot (.inl 3)
  have hp4 := hnot (.inl 4)
  have hp5 := hnot (.inl 5)
  fin_cases i <;> fin_cases j <;> cases s <;>
    simp_all [straightPhysicalActive,straightPhysicalSectorKind,straightPhysicalNext,straightPhysicalRoot,
      straightPhysicalPort,straightPhysicalVertex,straightPhysicalCenter,straightPhysicalEnds,cellsOf,
      lace_up,lace_down,Prod.mk.injEq] <;> omega
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_straightPhysicalInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) : Finset Vertex :=
  verts (p.part i) \ straightPhysicalGlobalSet a b

lemma rootAny_straightPhysicalInterior_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (w : Vertex) :
    w∈rootAny_straightPhysicalInterior p i ↔ w∈verts (p.part i) ∧
      ∀ k,w≠straightPhysicalVertex a b k := by
  simp only [rootAny_straightPhysicalInterior,straightPhysicalGlobalSet,Finset.mem_sdiff,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun k e=>hn ⟨k,e.symm⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun ⟨k,e⟩=>hn k e.symm⟩

def rootAny_straightPhysicalNextInside {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (j : Fin 2) : rootAny_straightPhysicalInterior p i :=
  ⟨straightPhysicalNext a b i j,(rootAny_straightPhysicalInterior_iff p i _).mpr
    ⟨(vert_iff _ _).mpr ⟨_,p.root_mem i,straightPhysicalNext_root_mem a b i hi j⟩,
      straightPhysicalNext_not_global a b i hi j⟩⟩

lemma rootAny_straightPhysicalNextInside_injective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i)
    (hk : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=2) :
    Function.Injective (rootAny_straightPhysicalNextInside p i hi) := by
  intro j k h
  exact straightPhysicalNext_injective a b i hk (congrArg Subtype.val h)

lemma rootAny_straightPhysicalNextInside_coincident {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3) :
    rootAny_straightPhysicalNextInside p i hi 0=rootAny_straightPhysicalNextInside p i hi 1 :=
  Subtype.ext (straightPhysicalNext_coincident a b i hk)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

lemma straightPhysical_center_lace_global (a b : ℤ) (j : Fin 4) (v : Vertex)
    (h : lace (straightPhysicalCenter a b j) v) :
    ∃ k : Fin 6 ⊕ Fin 4,v=straightPhysicalVertex a b k := by
  obtain ⟨x,y,t⟩ := v
  rw [Sum.exists]
  fin_cases j <;> cases t <;>
    simp_all [straightPhysicalVertex,straightPhysicalCenter,straightPhysicalPort,
      lace_up,lace_down,Fin.exists_fin_succ,Prod.mk.injEq] <;> omega

lemma straightPhysical_ports_no_lace (a b : ℤ) (i j : Fin 6) :
    ¬lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := by
  fin_cases i <;> fin_cases j <;>
    simp [straightPhysicalPort,lace_up,lace_down,Prod.mk.injEq] <;> omega


                                                                    
                                                                   
                                    
theorem rootAny_straightPhysical_local_internal_port_edge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (j : Fin 2) (u : rootAny_straightPhysicalInterior p i) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val ↔
      ∃ hi : straightPhysicalActive i,u=rootAny_straightPhysicalNextInside p i hi j := by
  obtain ⟨k,hki,hk⟩ := straightPhysical_global_other_root a b i (.inl (straightPhysicalEnds i j))
  have H' : straightPhysicalPort a b (straightPhysicalEnds i j)∈verts (p.part k) :=
    (rootAny_straightPhysical_global_vertex_sector_iff p k (.inl (straightPhysicalEnds i j))).mpr hk
  rw [rootAny_sector_shared_vertex_edge_iff_general p i k hki.symm _ _ H']
  constructor
  · intro h
    obtain ⟨c,hc,hmem⟩ := h.2.2
    rw [Finset.mem_singleton.mp hmem] at hc
    obtain ⟨hi,he⟩ := straightPhysicalNext_lace_unique a b i j u.val (Finset.mem_inter.mp hc).2
      ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).2 ⟨h.1,h.2.1⟩
    exact ⟨hi,Subtype.ext he⟩
  · rintro ⟨hi,rfl⟩
    have hl := straightPhysicalNext_lace a b i hi j
    have hport : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b (straightPhysicalEnds i j)) :=
      (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hport,straightPhysicalNext_root_mem a b i hi j⟩,
      Finset.mem_singleton_self _⟩⟩

lemma rootAny_straightPhysical_local_internal_active {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalActive i) (j : Fin 2) (u : rootAny_straightPhysicalInterior p i) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val ↔
      u=rootAny_straightPhysicalNextInside p i hi j := by
  rw [rootAny_straightPhysical_local_internal_port_edge]
  constructor
  · rintro ⟨h,e⟩
    exact e
  · exact fun h=>⟨hi,h⟩

theorem rootAny_straightPhysical_internal_edge_iff {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) (v : Vertex) :
    IsEdge H u.val v ↔ IsEdge (p.part i) u.val v := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := (rootAny_sector_edge_cover_general p _ _).mp h
    obtain ⟨hi,hnot⟩ := (rootAny_straightPhysicalInterior_iff p i u.val).mp u.property
    have e := rootAny_straightPhysical_sector_interior_unique p u.val hnot i j hi (edge_left_vertex hj)
    exact e ▸ hj
  · intro h
    exact (rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩

lemma rootAny_straightPhysical_internal_port_missing {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i k : Fin 6)
    (hk : k∉Finset.univ.image (straightPhysicalEnds i)) (u : rootAny_straightPhysicalInterior p i) :
    ¬IsEdge H (straightPhysicalPort a b k) u.val := by
  intro h
  have he := (rootAny_straightPhysical_internal_edge_iff p i u _).mp (physical_edge_symm h)
  have hv := (rootAny_straightPhysical_global_vertex_sector_iff p i (.inl k)).mp (edge_right_vertex he)
  exact hk ((straightPhysicalPort_root_iff a b i k).mp hv)

lemma rootAny_straightPhysical_internal_center_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) (j : Fin 4) :
    ¬IsEdge H (straightPhysicalCenter a b j) u.val := by
  intro h
  obtain ⟨k,hk⟩ := straightPhysical_center_lace_global a b j u.val ⟨h.1,h.2.1⟩
  exact ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).2 k hk

lemma rootAny_straightPhysical_internal_cross_noedge {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i j : Fin 6)
    (hij : i≠j) (u : rootAny_straightPhysicalInterior p i) (v : rootAny_straightPhysicalInterior p j) :
    ¬IsEdge H u.val v.val := by
  intro h
  have he := (rootAny_straightPhysical_internal_edge_iff p i u _).mp h
  obtain ⟨hj,hnot⟩ := (rootAny_straightPhysicalInterior_iff p j v.val).mp v.property
  exact hij ((rootAny_straightPhysical_sector_interior_unique p v.val hnot j i hj (edge_right_vertex he)).symm)

                                                                     
                                                                                         
theorem straightPhysical_global_edge_iff_lace {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b)) (i j : Fin 6 ⊕ Fin 4) :
    IsEdge H (straightPhysicalVertex a b i) (straightPhysicalVertex a b j) ↔
      lace (straightPhysicalVertex a b i) (straightPhysicalVertex a b j) := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1⟩
  · intro hl
    have main (k : Fin 4) (v : Vertex) (h : lace (straightPhysicalCenter a b k) v) :
      IsEdge H (straightPhysicalCenter a b k) v := by
      obtain ⟨c,hc⟩ : (cellsOf (straightPhysicalCenter a b k)∩cellsOf v).Nonempty :=
        Finset.card_pos.mp (by rw [h.2];decide)
      exact ⟨h.1,h.2,⟨c,hc,straightPhysical_center_full hC k (Finset.mem_inter.mp hc).1⟩⟩
    rcases i with i|i <;> rcases j with j|j
    · exact False.elim (straightPhysical_ports_no_lace a b i j hl)
    · exact physical_edge_symm (main j _ (lace_symm hl))
    · exact main i _ hl
    · exact main i _ hl

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

def rootAny_straightPhysicalLocalEmbedding {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_straightPhysicalInterior p i ⊕ Fin 2) ↪ Vertex where
  toFun := Sum.elim Subtype.val (fun j=>straightPhysicalPort a b (straightPhysicalEnds i j))
  inj' := by
    intro x y h
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p i x.val).mp x.property).2 (.inl (straightPhysicalEnds i y)) h)
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p i y.val).mp y.property).2 (.inl (straightPhysicalEnds i x)) h.symm)
    · exact congrArg Sum.inr ((straightPhysicalEnds_injective i) (Sum.inl.inj ((straightPhysicalVertex_injective a b)
        (show straightPhysicalVertex a b (.inl (straightPhysicalEnds i x)) =
          straightPhysicalVertex a b (.inl (straightPhysicalEnds i y)) from h))))


lemma rootAny_straightPhysicalLocalEmbedding_inl {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (u : rootAny_straightPhysicalInterior p i) :
    rootAny_straightPhysicalLocalEmbedding p i (.inl u)=u.val := rfl

lemma rootAny_straightPhysicalLocalEmbedding_inr {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    rootAny_straightPhysicalLocalEmbedding p i (.inr j)=straightPhysicalPort a b (straightPhysicalEnds i j) := rfl


lemma rootAny_straightPhysicalLocalEmbedding_no_center {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i ⊕ Fin 2) (j : Fin 4) :
    rootAny_straightPhysicalLocalEmbedding p i u≠straightPhysicalCenter a b j := by
  cases u with
  | inl u => exact ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).2 (.inr j)
  | inr k =>
    intro h
    have H := straightPhysicalVertex_injective a b (show straightPhysicalVertex a b (.inl (straightPhysicalEnds i k)) =
      straightPhysicalVertex a b (.inr j) from h)
    contradiction

abbrev SelectedStraightPhysicalSectorCenter (i : Fin 6) :=
  {k : Fin 4 // i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k}

def selectedStraightPhysicalWholeSectorVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) : Vertex :=
  Sum.elim (rootAny_straightPhysicalLocalEmbedding p i) (fun k=>straightPhysicalCenter a b k.val) u

lemma selectedStraightPhysicalWholeSectorVertex_mem {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) :
    selectedStraightPhysicalWholeSectorVertex p i u∈verts (p.part i) := by
  rcases u with (u|u)|u
  · exact ((rootAny_straightPhysicalInterior_iff p i u.val).mp u.property).1
  · apply (rootAny_straightPhysical_global_vertex_sector_iff p i (.inl (straightPhysicalEnds i u))).mpr
    exact (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩)
  · apply (rootAny_straightPhysical_global_vertex_sector_iff p i (.inr u.val)).mpr
    exact (straightPhysical_center_root_iff a b i u.val).mpr u.property

def selectedStraightPhysicalWholeSectorMap {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : (rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) : verts (p.part i) :=
  ⟨selectedStraightPhysicalWholeSectorVertex p i u,selectedStraightPhysicalWholeSectorVertex_mem p i u⟩

theorem selectedStraightPhysicalWholeSectorMap_bijective {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    Function.Bijective (selectedStraightPhysicalWholeSectorMap p i) := by
  classical
  constructor
  · intro j k h
    have e := congrArg Subtype.val h
    rcases j with j|j <;> rcases k with k|k
    · exact congrArg Sum.inl ((rootAny_straightPhysicalLocalEmbedding p i).injective e)
    · exact False.elim (rootAny_straightPhysicalLocalEmbedding_no_center p i j k.val e)
    · exact False.elim (rootAny_straightPhysicalLocalEmbedding_no_center p i k j.val e.symm)
    · have h' : (Sum.inr j.val : Fin 6⊕Fin 4)=Sum.inr k.val :=
        straightPhysicalVertex_injective a b e
      exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h'))
  · intro w
    by_cases h : ∃ k : Fin 6⊕Fin 4,w.val=straightPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      have hw : straightPhysicalVertex a b k∈verts (p.part i) := hk ▸ w.property
      have hr := (rootAny_straightPhysical_global_vertex_sector_iff p i k).mp hw
      rcases k with k|k
      · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ((straightPhysicalPort_root_iff a b i k).mp hr)
        refine ⟨.inl (.inr j),Subtype.ext ?_⟩
        change straightPhysicalPort a b (straightPhysicalEnds i j)=w.val
        rw [hj,hk]
        rfl
      · have hk' := (straightPhysical_center_root_iff a b i k).mp hr
        exact ⟨.inr ⟨k,hk'⟩,Subtype.ext hk.symm⟩
    · have hn : ∀ k : Fin 6⊕Fin 4,w.val≠straightPhysicalVertex a b k := fun k e=>h ⟨k,e⟩
      have hmem : w.val∈rootAny_straightPhysicalInterior p i :=
        (rootAny_straightPhysicalInterior_iff p i _).mpr ⟨w.property,hn⟩
      exact ⟨.inl (.inl ⟨w.val,hmem⟩),Subtype.ext rfl⟩

noncomputable def selectedStraightPhysicalWholeSectorEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    ((rootAny_straightPhysicalInterior p i⊕Fin 2)⊕SelectedStraightPhysicalSectorCenter i) ≃ verts (p.part i) :=
  Equiv.ofBijective _ (selectedStraightPhysicalWholeSectorMap_bijective p i)

abbrev rootAny_StraightPhysicalAllInterior {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) :=
  Σ i : Fin 6, rootAny_straightPhysicalInterior p i


def rootAny_straightPhysicalGlobalPhysicalVertex {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (u : rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : Vertex :=
  Sum.elim (fun v=>v.2.val) (straightPhysicalVertex a b) u


lemma rootAny_straightPhysicalGlobalPhysicalVertex_mem {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (u : rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) :
    rootAny_straightPhysicalGlobalPhysicalVertex p u∈verts H := by
  rcases u with u|u
  · exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨u.1,((rootAny_straightPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).1⟩
  · obtain ⟨j,hj,hroot⟩ := straightPhysical_global_other_root a b 0 u
    exact (rootAny_sector_vertex_cover_general p _).mpr
      ⟨j,(rootAny_straightPhysical_global_vertex_sector_iff p j u).mpr hroot⟩


def rootAny_straightPhysicalGlobalMap {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (u : rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4)) : verts H :=
  ⟨rootAny_straightPhysicalGlobalPhysicalVertex p u,rootAny_straightPhysicalGlobalPhysicalVertex_mem p u⟩


theorem rootAny_straightPhysicalGlobalMap_bijective {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) : Function.Bijective (rootAny_straightPhysicalGlobalMap p) := by
  classical
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    change rootAny_straightPhysicalGlobalPhysicalVertex p u=rootAny_straightPhysicalGlobalPhysicalVertex p v at H
    rcases u with u|u <;> rcases v with v|v
    · obtain ⟨i,u⟩ := u
      obtain ⟨j,v⟩ := v
      change u.val=v.val at H
      obtain ⟨hi,hnot⟩ := (rootAny_straightPhysicalInterior_iff p i u.val).mp u.property
      obtain ⟨hj,_⟩ := (rootAny_straightPhysicalInterior_iff p j v.val).mp v.property
      have e : i=j := rootAny_straightPhysical_sector_interior_unique p u.val hnot i j hi (H.symm ▸ hj)
      subst j
      have e' : u=v := Subtype.ext H
      subst v
      rfl
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p u.1 u.2.val).mp u.2.property).2 v H)
    · exact False.elim (((rootAny_straightPhysicalInterior_iff p v.1 v.2.val).mp v.2.property).2 u H.symm)
    · exact congrArg Sum.inr ((straightPhysicalVertex_injective a b) H)
  · intro w
    by_cases h : ∃ k : Fin 6 ⊕ Fin 4,w.val=straightPhysicalVertex a b k
    · obtain ⟨k,hk⟩ := h
      exact ⟨.inr k,Subtype.ext hk.symm⟩
    · obtain ⟨i,hi⟩ := (rootAny_sector_vertex_cover_general p w.val).mp w.property
      have hn (k : Fin 6 ⊕ Fin 4) : w.val≠straightPhysicalVertex a b k := fun he=>h ⟨k,he⟩
      let wi : rootAny_straightPhysicalInterior p i := ⟨w.val,(rootAny_straightPhysicalInterior_iff p i w.val).mpr ⟨hi,hn⟩⟩
      exact ⟨.inl ⟨i,wi⟩,Subtype.ext rfl⟩


noncomputable def rootAny_straightPhysicalGlobalEquiv {a b : ℤ} {H : Finset Cell}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) :
    rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4) ≃ verts H :=
  Equiv.ofBijective (rootAny_straightPhysicalGlobalMap p) (rootAny_straightPhysicalGlobalMap_bijective p)



end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end





section
namespace Astra2.BenzenoidThreeAdjacent

/-- All true root-sector diagonal masses are nonnegative. The three
same-colour two-port Schur data are PSD. For the actual five root
cells of the selected path, these facts imply the five real
determinant-deficit factors used in the compact Fourier table. -/
theorem tripleFiveSector_psd_factors
    (a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 s m e : ℝ)
    (ha0 : 0 ≤ a0) (hb0 : 0 ≤ b0) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1)
    (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) (ha3 : 0 ≤ a3) (hb3 : 0 ≤ b3)
    (ha4 : 0 ≤ a4) (hb4 : 0 ≤ b4) (hs : s^2 ≤ a0*b0)
    (hm : m^2 ≤ a1*b1) (he : e^2 ≤ a2*b2) :
    let U0 := 1+a0+a1
    let U1 := 1+b0+a4
    let U2 := 1+b1+a2
    let U3 := 1+b2+a3
    let U4 := 1+b3+b4
    0 ≤ U0*U1-s^2 ∧ 0 ≤ U0*U2-m^2 ∧ 0 ≤ U2*U3-e^2 ∧
      0 ≤ U0*U1*U2-U1*m^2-U2*s^2 ∧ 0 ≤ U0*U2*U3-U0*e^2-U3*m^2 := by
  dsimp only
  let U0 := 1+a0+a1
  let U1 := 1+b0+a4
  let U2 := 1+b1+a2
  let U3 := 1+b2+a3
  have h0 : 0 ≤ U0 := by unfold U0;positivity
  have h1 : 0 ≤ U1 := by unfold U1;positivity
  have h2 : 0 ≤ U2 := by unfold U2;positivity
  have h3 : 0 ≤ U3 := by unfold U3;positivity
  have hs' : s^2 ≤ a0*U1 := hs.trans (mul_le_mul_of_nonneg_left (by unfold U1;linarith) ha0)
  have hm' : m^2 ≤ a1*U2 := hm.trans (mul_le_mul_of_nonneg_left (by unfold U2;linarith) ha1)
  have hm'' : m^2 ≤ b1*U0 := by
    calc
      _ ≤ b1*a1 := by simpa only [mul_comm b1 a1] using hm
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold U0;linarith) hb1
  have he' : e^2 ≤ a2*U3 := he.trans (mul_le_mul_of_nonneg_left (by unfold U3;linarith) ha2)
  change 0 ≤ U0*U1-s^2 ∧ 0 ≤ U0*U2-m^2 ∧ 0 ≤ U2*U3-e^2 ∧
      0 ≤ U0*U1*U2-U1*m^2-U2*s^2 ∧ 0 ≤ U0*U2*U3-U0*e^2-U3*m^2
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact sub_nonneg.mpr (hs'.trans (mul_le_mul_of_nonneg_right (by unfold U0;linarith) h1))
  · exact sub_nonneg.mpr (hm'.trans (mul_le_mul_of_nonneg_right (by unfold U0;linarith) h2))
  · exact sub_nonneg.mpr (he'.trans (mul_le_mul_of_nonneg_right (by unfold U2;linarith) h3))
  · have H0 : 0 ≤ U1*U2 := mul_nonneg h1 h2
    have H1 : 0 ≤ (a0*U1-s^2)*U2 := mul_nonneg (sub_nonneg.mpr hs') h2
    have H2 : 0 ≤ (a1*U2-m^2)*U1 := mul_nonneg (sub_nonneg.mpr hm') h1
    calc
      0 ≤ U1*U2+(a0*U1-s^2)*U2+(a1*U2-m^2)*U1 := add_nonneg (add_nonneg H0 H1) H2
      _=_ := by unfold U0;ring
  · have H0 : 0 ≤ U0*U3 := mul_nonneg h0 h3
    have H1 : 0 ≤ (b1*U0-m^2)*U3 := mul_nonneg (sub_nonneg.mpr hm'') h3
    have H2 : 0 ≤ (a2*U3-e^2)*U0 := mul_nonneg (sub_nonneg.mpr he') h0
    calc
      0 ≤ U0*U3+(b1*U0-m^2)*U3+(a2*U3-e^2)*U0 := add_nonneg (add_nonneg H0 H1) H2
      _=_ := by unfold U2;ring

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidThreeAdjacent
open scoped BigOperators

/-- All 36 actual conjugate-paired Laurent coefficients for the true
three-center five-port block. X=B+2K, and the five Q/G arguments abbreviate
the genuine two- and three-diagonal PSD expressions. The coefficient
table itself is not a determinant identity until its separately checked
Fourier expansion is joined. -/
noncomputable def tripleFiveCoefficients
    (B K C s m e f g U0 U1 U2 U3 U4 Q01 Q02 Q23 Gf Gg X : ℝ) :
    Fin 36 → ℝ :=
  ![C * g * (Gg + X * (Q02 + U0 * U3)),
    K * Q02 * f * g,
    C * f * (Gf + X * (Q02 + U1 * U2)),
    C * U0 * e * g * (B + 2 * K),
    e * (B * X ^ 2 * (U0 + U1) + B * X * (Q01 + U4 * (U0 + U1) + g ^ 2) + (B + K) * (Q01 * U4 + U0 * g ^ 2)),
    C * U0 * e * g * (B + 2 * K),
    K * U0 * e * f * g,
    C * e * f * (Q01 + X * (U0 + U1)),
    C * U3 * g * m * (B + 2 * K),
    K * m * (U1 * U3 * U4 + U1 * f ^ 2 + U3 * g ^ 2),
    -B * f * g * m * (B + 2 * K),
    C * U1 * f * m * (B + 2 * K),
    C * e * g * m * (B + 2 * K),
    K * e * m * (U1 * U4 + g ^ 2),
    e * f * g * m * (B + K),
    -C * U1 * e * f * m,
    -C * e * f * m * s,
    -e * f * g * m * s,
    K * U4 * e * m * s,
    -C * e * g * m * s,
    C * f * m * s * (B + 2 * K),
    f * g * m * s * (B + K),
    K * m * s * (U3 * U4 + f ^ 2),
    -C * U3 * g * m * s,
    C * e * f * s * (B + 2 * K),
    K * e * f * g * s,
    B * e * s * (B + 2 * K) * (B + 2 * K + U4),
    C * e * g * s * (B + 2 * K),
    C * U2 * f * s * (B + 2 * K),
    K * U2 * f * g * s,
    s * (B * X ^ 2 * (U2 + U3) + B * X * (Q23 + U4 * (U2 + U3) + f ^ 2) + (B + K) * (Q23 * U4 + U2 * f ^ 2)),
    C * g * s * (Q23 + X * (U2 + U3)),
    C * U2 * f * s * (B + 2 * K),
    B * e * s * (B + 2 * K) * (B + 2 * K + U4),
    C * e * g * s * (B + 2 * K),
    C * e * f * s * (B + 2 * K)]

/-- On genuine sector scalar data the only six possibly negative
phase coefficients are the designated angular debt terms. -/
theorem tripleFiveCoefficients_nonneg_except
    (B K C s m e f g U0 U1 U2 U3 U4 Q01 Q02 Q23 Gf Gg X : ℝ)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hs : 0 ≤ s) (hm : 0 ≤ m) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (h0 : 0 ≤ U0) (h1 : 0 ≤ U1) (h2 : 0 ≤ U2) (h3 : 0 ≤ U3) (h4 : 0 ≤ U4)
    (h01 : 0 ≤ Q01) (h02 : 0 ≤ Q02) (h23 : 0 ≤ Q23)
    (hgf : 0 ≤ Gf) (hgg : 0 ≤ Gg) (hX : 0 ≤ X)
    (i : Fin 36) (hi : i ∉ ({10,15,16,17,19,23} : Finset (Fin 36))) :
    0 ≤ tripleFiveCoefficients B K C s m e f g U0 U1 U2 U3 U4 Q01 Q02 Q23 Gf Gg X i := by
  fin_cases i
  · change 0 ≤ C * g * (Gg + X * (Q02 + U0 * U3))
    positivity
  · change 0 ≤ K * Q02 * f * g
    positivity
  · change 0 ≤ C * f * (Gf + X * (Q02 + U1 * U2))
    positivity
  · change 0 ≤ C * U0 * e * g * (B + 2 * K)
    positivity
  · change 0 ≤ e * (B * X ^ 2 * (U0 + U1) + B * X * (Q01 + U4 * (U0 + U1) + g ^ 2) + (B + K) * (Q01 * U4 + U0 * g ^ 2))
    positivity
  · change 0 ≤ C * U0 * e * g * (B + 2 * K)
    positivity
  · change 0 ≤ K * U0 * e * f * g
    positivity
  · change 0 ≤ C * e * f * (Q01 + X * (U0 + U1))
    positivity
  · change 0 ≤ C * U3 * g * m * (B + 2 * K)
    positivity
  · change 0 ≤ K * m * (U1 * U3 * U4 + U1 * f ^ 2 + U3 * g ^ 2)
    positivity
  · exfalso; exact hi (by decide)
  · change 0 ≤ C * U1 * f * m * (B + 2 * K)
    positivity
  · change 0 ≤ C * e * g * m * (B + 2 * K)
    positivity
  · change 0 ≤ K * e * m * (U1 * U4 + g ^ 2)
    positivity
  · change 0 ≤ e * f * g * m * (B + K)
    positivity
  · exfalso; exact hi (by decide)
  · exfalso; exact hi (by decide)
  · exfalso; exact hi (by decide)
  · change 0 ≤ K * U4 * e * m * s
    positivity
  · exfalso; exact hi (by decide)
  · change 0 ≤ C * f * m * s * (B + 2 * K)
    positivity
  · change 0 ≤ f * g * m * s * (B + K)
    positivity
  · change 0 ≤ K * m * s * (U3 * U4 + f ^ 2)
    positivity
  · exfalso; exact hi (by decide)
  · change 0 ≤ C * e * f * s * (B + 2 * K)
    positivity
  · change 0 ≤ K * e * f * g * s
    positivity
  · change 0 ≤ B * e * s * (B + 2 * K) * (B + 2 * K + U4)
    positivity
  · change 0 ≤ C * e * g * s * (B + 2 * K)
    positivity
  · change 0 ≤ C * U2 * f * s * (B + 2 * K)
    positivity
  · change 0 ≤ K * U2 * f * g * s
    positivity
  · change 0 ≤ s * (B * X ^ 2 * (U2 + U3) + B * X * (Q23 + U4 * (U2 + U3) + f ^ 2) + (B + K) * (Q23 * U4 + U2 * f ^ 2))
    positivity
  · change 0 ≤ C * g * s * (Q23 + X * (U2 + U3))
    positivity
  · change 0 ≤ C * U2 * f * s * (B + 2 * K)
    positivity
  · change 0 ≤ B * e * s * (B + 2 * K) * (B + 2 * K + U4)
    positivity
  · change 0 ≤ C * e * g * s * (B + 2 * K)
    positivity
  · change 0 ≤ C * e * f * s * (B + 2 * K)
    positivity

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

/-- Scalar data of the actual five root sectors of a protected
three-center physical path. All same-colour sectors are PSD. Only
the endpoint pair sectors require distinct exterior vertices and
therefore the half-modulus bounds. -/
structure TripleFiveData where
  t : ℝ
  X : ℝ
  B : ℝ
  K : ℝ
  C : ℝ
  t_nonneg : 0 ≤ t
  X_eq : X = t^2
  B_nonneg : 0 ≤ B
  K_nonneg : 0 ≤ K
  C_nonneg : 0 ≤ C
  X_split : X = B+2*K
  BK : B*X = K
  CK : C^2 = B*K
  KC : K = t*C
  KX : K*(1+2*X) = X^2
  a : Fin 5 → ℝ
  b : Fin 5 → ℝ
  a_nonneg : ∀ i,0 ≤ a i
  b_nonneg : ∀ i,0 ≤ b i
  s : ℝ
  m : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  s_nonneg : 0 ≤ s
  m_nonneg : 0 ≤ m
  e_nonneg : 0 ≤ e
  f_nonneg : 0 ≤ f
  g_nonneg : 0 ≤ g
  s_half : 2*s ≤ X
  e_half : 2*e ≤ X
  m_bound : m ≤ X
  f_bound : f ≤ X
  g_bound : g ≤ X
  s_psd : s^2 ≤ a 0*b 0
  m_psd : m^2 ≤ a 1*b 1
  e_psd : e^2 ≤ a 2*b 2
  s_a : s^2 ≤ X*a 0
  s_b : s^2 ≤ X*b 0
  m_a : m^2 ≤ X*a 1
  m_b : m^2 ≤ X*b 1
  e_a : e^2 ≤ X*a 2
  e_b : e^2 ≤ X*b 2
  f_b : f^2 ≤ X*b 3
  g_b : g^2 ≤ X*b 4

namespace TripleFiveData

noncomputable def U0 (d : TripleFiveData) : ℝ := 1+d.a 0+d.a 1
noncomputable def U1 (d : TripleFiveData) : ℝ := 1+d.b 0+d.a 4
noncomputable def U2 (d : TripleFiveData) : ℝ := 1+d.b 1+d.a 2
noncomputable def U3 (d : TripleFiveData) : ℝ := 1+d.b 2+d.a 3
noncomputable def U4 (d : TripleFiveData) : ℝ := 1+d.b 3+d.b 4
noncomputable def Q01 (d : TripleFiveData) : ℝ := d.U0*d.U1-d.s^2
noncomputable def Q02 (d : TripleFiveData) : ℝ := d.U0*d.U2-d.m^2
noncomputable def Q23 (d : TripleFiveData) : ℝ := d.U2*d.U3-d.e^2
noncomputable def Gf (d : TripleFiveData) : ℝ := d.U0*d.U1*d.U2-d.U1*d.m^2-d.U2*d.s^2
noncomputable def Gg (d : TripleFiveData) : ℝ := d.U0*d.U2*d.U3-d.U0*d.e^2-d.U3*d.m^2
noncomputable def coeff (d : TripleFiveData) : Fin 36 → ℝ :=
  tripleFiveCoefficients d.B d.K d.C d.s d.m d.e d.f d.g d.U0 d.U1 d.U2 d.U3 d.U4
    d.Q01 d.Q02 d.Q23 d.Gf d.Gg d.X

lemma X_nonneg (d : TripleFiveData) : 0 ≤ d.X := by rw [d.X_eq];positivity
lemma U0_one (d : TripleFiveData) : 1 ≤ d.U0 := by unfold U0; linarith [d.a_nonneg 0,d.a_nonneg 1]
lemma U1_one (d : TripleFiveData) : 1 ≤ d.U1 := by unfold U1; linarith [d.b_nonneg 0,d.a_nonneg 4]
lemma U2_one (d : TripleFiveData) : 1 ≤ d.U2 := by unfold U2; linarith [d.b_nonneg 1,d.a_nonneg 2]
lemma U3_one (d : TripleFiveData) : 1 ≤ d.U3 := by unfold U3; linarith [d.b_nonneg 2,d.a_nonneg 3]
lemma U4_one (d : TripleFiveData) : 1 ≤ d.U4 := by unfold U4; linarith [d.b_nonneg 3,d.b_nonneg 4]
lemma U0_nonneg (d : TripleFiveData) : 0 ≤ d.U0 := zero_le_one.trans d.U0_one
lemma U1_nonneg (d : TripleFiveData) : 0 ≤ d.U1 := zero_le_one.trans d.U1_one
lemma U2_nonneg (d : TripleFiveData) : 0 ≤ d.U2 := zero_le_one.trans d.U2_one
lemma U3_nonneg (d : TripleFiveData) : 0 ≤ d.U3 := zero_le_one.trans d.U3_one
lemma U4_nonneg (d : TripleFiveData) : 0 ≤ d.U4 := zero_le_one.trans d.U4_one
lemma psd_factors (d : TripleFiveData) :
    0 ≤ d.Q01 ∧ 0 ≤ d.Q02 ∧ 0 ≤ d.Q23 ∧ 0 ≤ d.Gf ∧ 0 ≤ d.Gg := by
  exact tripleFiveSector_psd_factors (d.a 0) (d.b 0) (d.a 1) (d.b 1)
    (d.a 2) (d.b 2) (d.a 3) (d.b 3) (d.a 4) (d.b 4) d.s d.m d.e
    (d.a_nonneg 0) (d.b_nonneg 0) (d.a_nonneg 1) (d.b_nonneg 1)
    (d.a_nonneg 2) (d.b_nonneg 2) (d.a_nonneg 3) (d.b_nonneg 3)
    (d.a_nonneg 4) (d.b_nonneg 4) d.s_psd d.m_psd d.e_psd

lemma Q01_lower (d : TripleFiveData) : d.a 1*d.b 0 ≤ d.Q01 := by
  unfold Q01 U0 U1
  nlinarith only [d.s_psd,d.a_nonneg 0,d.a_nonneg 1,d.b_nonneg 0,d.a_nonneg 4,
    mul_nonneg (d.a_nonneg 0) (d.a_nonneg 4),mul_nonneg (d.a_nonneg 1) (d.a_nonneg 4)]

lemma Q23_lower (d : TripleFiveData) : d.b 1*d.b 2 ≤ d.Q23 := by
  unfold Q23 U2 U3
  nlinarith only [d.e_psd,d.b_nonneg 1,d.a_nonneg 2,d.b_nonneg 2,d.a_nonneg 3,
    mul_nonneg (d.b_nonneg 1) (d.a_nonneg 3),mul_nonneg (d.a_nonneg 2) (d.a_nonneg 3)]

lemma coeff_nonneg (d : TripleFiveData) (i : Fin 36)
    (hi : i ∉ ({10,15,16,17,19,23} : Finset (Fin 36))) : 0 ≤ d.coeff i := by
  obtain ⟨h01,h02,h23,hgf,hgg⟩ := d.psd_factors
  exact tripleFiveCoefficients_nonneg_except d.B d.K d.C d.s d.m d.e d.f d.g
    d.U0 d.U1 d.U2 d.U3 d.U4 d.Q01 d.Q02 d.Q23 d.Gf d.Gg d.X
    d.B_nonneg d.K_nonneg d.C_nonneg d.s_nonneg d.m_nonneg d.e_nonneg d.f_nonneg d.g_nonneg
    d.U0_nonneg d.U1_nonneg d.U2_nonneg d.U3_nonneg d.U4_nonneg
    h01 h02 h23 hgf hgg d.X_nonneg i hi

end TripleFiveData
end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder

/-- All entries of the actual weighted resolvent have magnitude at most
one, including the coincident outer neighbor of two physical ports. -/
theorem weighted_inverse_all_entry_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ) (i j : ι) :
    ‖(weightedShift A r t)⁻¹ i j‖ ≤ 1 := by
  let R := (weightedShift A r t)⁻¹
  have H := (weighted_cross_inverse_entry_bounds A r hr color s hA hz t i i).1
  change ‖R i i‖^2 ≤ (R i i).re at H
  have Hre : (R i i).re ≤ ‖R i i‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
  have Hd : ‖R i i‖ ≤ 1 := by
    by_contra hn
    have Hlt := lt_of_not_ge hn
    have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i i‖ by linarith only [Hlt])
    nlinarith only [H,Hre,hpos]
  have Hij := (weighted_cross_inverse_entry_bounds A r hr color s hA hz t i j).1
  change ‖R i j‖^2 ≤ (R i i).re at Hij
  have HH := Hij.trans (Hre.trans Hd)
  change ‖R i j‖ ≤ 1
  by_contra hn
  have Hlt := lt_of_not_ge hn
  have hpos := mul_pos (sub_pos.mpr Hlt) (show 0 < ‖R i j‖+1 by positivity)
  nlinarith only [HH,hpos]

/-- At every unit-weighted physical two-port exterior interface the
Schur off-diagonal amplitude cannot exceed t squared. This bound does
not assume distinct neighboring exterior vertices or same colour. -/
theorem weighted_effective_all_port_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (z : Fin 2 → ℂ) (hm : ∀ j,‖z j‖=1) :
    (dataOf (weightedShift A r t).det.re
      (effectiveSector e z (weightedShift A r t) t)).b ≤ t^2 := by
  let D := weightedShift A r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t 0 1‖ ≤ t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) hm]
  have H := weighted_inverse_all_entry_norm_le_one A r hr color s hA hz t (e 0) (e 1)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one] using H'

end Astra2.BenzenoidOneInterior
end

section

namespace Astra2.BenzenoidOneInterior
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Submatrix of the actual weighted same-colour inverse is positive
semidefinite even when two retained port-neighbors coincide. Only
the upper identity contraction (not needed here) requires injectivity. -/
theorem weighted_same_color_submatrix_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) :
    ((weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)).PosSemidef := by
  classical
  let C := bipartiteBlock color s (fluxNormalize A r)
  let G := (1+t^2 • (Cᴴ*C))⁻¹
  have hG := gram_inverse_contraction C (t^2) (sq_nonneg t)
  have hP : (G.submatrix e e).PosSemidef := hG.1.submatrix e
  let J := fluxScale (fun j=>(r (e j).val)⁻¹)
  have hj : Jᴴ=J := by
    ext i j
    by_cases h : i=j
    · subst j; simp [J,fluxScale,Matrix.conjTranspose_apply]
    · simp [J,fluxScale,Matrix.conjTranspose_apply,h,Ne.symm h]
  have heq : (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)=
      J*(G.submatrix e e)*J := by
    ext j k
    rw [weightedShift_inverse A r (fun i=>by linarith [hr i]) color s hA hz t]
    simp only [Matrix.submatrix_apply,J,fluxScale,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [bipartite_same_color_inverse (fluxNormalize A r) color s
      (fluxNormalize_hermitian A r hA) (fluxNormalize_same_color A r color hz) t (e j) (e k)]
  rw [heq]
  -- Use the Hermitian real diagonal on the right, with its exact equality.
  have H := hP.conjTranspose_mul_mul_same J
  simpa only [hj] using H

/-- The central sector's two ports have the same actual exterior
neighbor. Its Schur sector is PSD for every phase and at zero phase
has nonnegative real cross sign, with no false half-modulus bound. -/
theorem weighted_coincident_port_sector_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → {i // ¬color i≠s}) (z : Fin 2 → ℂ) :
    (effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t).PosSemidef := by
  let P := (weightedShift A r t)⁻¹.submatrix (fun j=>(e j).val) (fun j=>(e j).val)
  have hP := weighted_same_color_submatrix_psd A r hr color s hA hz t e
  have heq : effectiveSector (fun j=>(e j).val) z (weightedShift A r t) t=gramSector P z (t^2) := by
    ext i j;rw [effectiveSector_apply];rfl
  rw [heq]
  exact gramSector_posSemidef _ _ _ (sq_nonneg t) hP

lemma weighted_coincident_port_zero_cross_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j → A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (he : e 0=e 1) :
    0 ≤ effectiveSector e (fun _=>1) (weightedShift A r t) t 0 1 := by
  rw [effectiveSector_apply]
  have H := weighted_inverse_diagonal_nonneg A r (fun i=>by linarith [hr i])
    color s hA hz t (e 0)
  rw [←he]
  simp only [star_one,mul_one,one_mul]
  exact mul_nonneg (by exact_mod_cast sq_nonneg t) H

end Astra2.BenzenoidOneInterior
end


section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
noncomputable def rootAny_straightPhysicalZ {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (j : Fin 2) : ℂ :=
  phaseZ θ (rootAny_straightPhysicalNextInside p i hi j).val (straightPhysicalPort a b (straightPhysicalEnds i j))

noncomputable def rootAny_straightPhysicalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (Fin 2) ℂ := by
  classical
  exact fun u j=>if IsEdge (p.part i) u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) then
    Complex.I*(t:ℂ)*phaseZ θ u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) else 0

noncomputable def rootAny_straightPhysicalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (rootAny_straightPhysicalInterior p i) ℂ := by
  classical
  exact fun j u=>if IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val then
    Complex.I*(t:ℂ)*phaseZ θ (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val else 0

noncomputable def rootAny_loadedStraightPhysicalD {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (rootAny_straightPhysicalInterior p i) ℂ :=
  loadedShift (p.part i) θ W r Subtype.val t

noncomputable def rootAny_loadedStraightPhysicalS {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*rootAny_straightPhysicalB p i θ t

lemma rootAny_loadedStraightPhysicalS_eq {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedStraightPhysicalS p i θ W r t= -rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*rootAny_straightPhysicalB p i θ t := rfl
theorem rootAny_loadedStraightPhysicalD_pos {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    0<(rootAny_loadedStraightPhysicalD p i θ W r t).det :=
  weightedShift_det_positive (loadedAdj (p.part i) θ W Subtype.val) _
    (fun z=>zero_lt_one.trans_le (hr z.val)) (fun z : rootAny_straightPhysicalInterior p i=>z.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t



lemma rootAny_straightPhysical_B_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (u : rootAny_straightPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalB p i θ t u j =
      (by classical exact if IsEdge (p.part i) u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) then
        Complex.I*(t:ℂ)*phaseZ θ u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) else 0) := rfl
lemma rootAny_straightPhysical_C_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v) (u : rootAny_straightPhysicalInterior p i)
    (j : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalC p i θ t j u =
      (by classical exact if IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val then
        Complex.I*(t:ℂ)*phaseZ θ (straightPhysicalPort a b (straightPhysicalEnds i j)) u.val else 0) := rfl

lemma rootAny_straightPhysicalB_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rootAny_straightPhysicalB p i θ t =
      terminalCouplingB (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) t := by
  classical
  ext u j
  rw [rootAny_straightPhysical_B_entry]
  have he : IsEdge (p.part i) u.val (straightPhysicalPort a b (straightPhysicalEnds i j)) ↔
      u=rootAny_straightPhysicalNextInside p i hi j :=
    ⟨fun h=>(rootAny_straightPhysical_local_internal_active p i hi j u).mp (physical_edge_symm h),
     fun h=>physical_edge_symm ((rootAny_straightPhysical_local_internal_active p i hi j u).mpr h)⟩
  rw [he]
  by_cases h : u=rootAny_straightPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingB,rootAny_straightPhysicalZ]
  · simp [terminalCouplingB,h]

lemma rootAny_straightPhysicalC_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (t : ℝ) :
    rootAny_straightPhysicalC p i θ t =
      terminalCouplingC (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) t := by
  classical
  ext j u
  rw [rootAny_straightPhysical_C_entry _ _ _ hθ,rootAny_straightPhysical_local_internal_active p i hi j u]
  by_cases h : u=rootAny_straightPhysicalNextInside p i hi j
  · subst u; simp [terminalCouplingC,rootAny_straightPhysicalZ,phaseZ_star θ hθ]
  · simp [terminalCouplingC,h]

theorem rootAny_loadedStraightPhysicalS_active {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ) (t : ℝ) :
    rootAny_loadedStraightPhysicalS p i θ W r t=
      effectiveSector (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ)
        (rootAny_loadedStraightPhysicalD p i θ W r t) t := by
  simp [rootAny_loadedStraightPhysicalS,rootAny_straightPhysicalB_active p i hi,
    rootAny_straightPhysicalC_active p i hi θ hθ,effectiveSector,Matrix.neg_mul]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex

end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix

noncomputable def rootAny_straightPhysicalGlobalShift {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix ((rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ((rootAny_StraightPhysicalAllInterior p ⊕ (Fin 6 ⊕ Fin 4))) ℂ :=
  physicalShift H θ (rootAny_straightPhysicalGlobalPhysicalVertex p) t


noncomputable def rootAny_straightPhysicalGlobalB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Σ i : Fin 6,rootAny_straightPhysicalInterior p i) (Fin 6 ⊕ Fin 4) ℂ := fun u v=>
      rootAny_straightPhysicalGlobalShift p θ t (.inl u) (.inr v)


noncomputable def rootAny_straightPhysicalGlobalC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    Matrix (Fin 6 ⊕ Fin 4) (Σ i : Fin 6,rootAny_straightPhysicalInterior p i) ℂ := fun u v=>
      rootAny_straightPhysicalGlobalShift p θ t (.inr u) (.inl v)


lemma rootAny_straightPhysicalGlobalB_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (u : rootAny_straightPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (straightPhysicalEnds i k))=rootAny_straightPhysicalB p i θ t u k := by
  classical
  rw [rootAny_straightPhysical_B_entry]
  simp [rootAny_straightPhysicalGlobalB,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_straightPhysicalGlobalPhysicalVertex,
    straightPhysicalVertex,rootAny_straightPhysical_internal_edge_iff p i u]


lemma rootAny_straightPhysicalGlobalC_terminal_entry {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u = -θ u v) (u : rootAny_straightPhysicalInterior p i) (k : Fin 2) (t : ℝ) :
    rootAny_straightPhysicalGlobalC p θ t (.inl (straightPhysicalEnds i k)) ⟨i,u⟩=rootAny_straightPhysicalC p i θ t k u := by
  classical
  rw [rootAny_straightPhysical_C_entry _ _ _ hθ]
  have h : IsEdge H (straightPhysicalPort a b (straightPhysicalEnds i k)) u.val ↔
      IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i k)) u.val :=
    ⟨fun he=>physical_edge_symm ((rootAny_straightPhysical_internal_edge_iff p i u _).mp (physical_edge_symm he)),
     fun he=>physical_edge_symm ((rootAny_straightPhysical_internal_edge_iff p i u _).mpr (physical_edge_symm he))⟩
  simp [rootAny_straightPhysicalGlobalC,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,h]


theorem rootAny_straightPhysicalGlobalB_rowBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (t : ℝ) :
    rowBlock (rootAny_straightPhysicalGlobalB p θ t) i=straightPhysicalExtendB i (rootAny_straightPhysicalB p i θ t) := by
  classical
  ext u v
  rcases v with k|k
  · by_cases h0 : k=straightPhysicalEnds i 0
    · subst k
      change rootAny_straightPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (straightPhysicalEnds i 0))=_
      rw [rootAny_straightPhysicalGlobalB_terminal_entry]
      simp [straightPhysicalExtendB]
    · by_cases h1 : k=straightPhysicalEnds i 1
      · subst k
        change rootAny_straightPhysicalGlobalB p θ t ⟨i,u⟩ (.inl (straightPhysicalEnds i 1))=_
        rw [rootAny_straightPhysicalGlobalB_terminal_entry]
        simp [straightPhysicalExtendB,h0]
      · have hk : k∉Finset.univ.image (straightPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno : ¬IsEdge H u.val (straightPhysicalPort a b k) :=
          fun h=>rootAny_straightPhysical_internal_port_missing p i k hk u (physical_edge_symm h)
        simp [rowBlock,straightPhysicalExtendB,rootAny_straightPhysicalGlobalB,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno,h0,h1]
  · have hno : ¬IsEdge H u.val (straightPhysicalCenter a b k) :=
      fun h=>rootAny_straightPhysical_internal_center_noedge p i u k (physical_edge_symm h)
    simp [rowBlock,straightPhysicalExtendB,rootAny_straightPhysicalGlobalB,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno]


theorem rootAny_straightPhysicalGlobalC_colBlock {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u = -θ u v) (t : ℝ) :
    colBlock (rootAny_straightPhysicalGlobalC p θ t) i=straightPhysicalExtendC i (rootAny_straightPhysicalC p i θ t) := by
  classical
  ext v u
  rcases v with k|k
  · by_cases h0 : k=straightPhysicalEnds i 0
    · subst k
      change rootAny_straightPhysicalGlobalC p θ t (.inl (straightPhysicalEnds i 0)) ⟨i,u⟩=_
      rw [rootAny_straightPhysicalGlobalC_terminal_entry _ _ _ hθ]
      simp [straightPhysicalExtendC]
    · by_cases h1 : k=straightPhysicalEnds i 1
      · subst k
        change rootAny_straightPhysicalGlobalC p θ t (.inl (straightPhysicalEnds i 1)) ⟨i,u⟩=_
        rw [rootAny_straightPhysicalGlobalC_terminal_entry _ _ _ hθ]
        simp [straightPhysicalExtendC,h0]
      · have hk : k∉Finset.univ.image (straightPhysicalEnds i) := by
          simp [Fin.exists_fin_succ,h0,h1,eq_comm]
        have hno := rootAny_straightPhysical_internal_port_missing p i k hk u
        simp [colBlock,straightPhysicalExtendC,rootAny_straightPhysicalGlobalC,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
          rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno,h0,h1]
  · have hno := rootAny_straightPhysical_internal_center_noedge p i u k
    simp [colBlock,straightPhysicalExtendC,rootAny_straightPhysicalGlobalC,rootAny_straightPhysicalGlobalShift,physicalShift,physicalAdj,
      rootAny_straightPhysicalGlobalPhysicalVertex,straightPhysicalVertex,hno]




end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators

noncomputable def straightPhysicalCenterPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) : Fin 4 → ℝ :=
  ![0,-θ (straightPhysicalCenter a b 0) (straightPhysicalCenter a b 1),-θ (straightPhysicalCenter a b 0) (straightPhysicalCenter a b 3) - θ (straightPhysicalCenter a b 3) (straightPhysicalCenter a b 2),-θ (straightPhysicalCenter a b 0) (straightPhysicalCenter a b 3)]

noncomputable def straightPhysicalPortPotential (a b : ℤ)
    (θ : Vertex → Vertex → ℝ) (i : Fin 6) : ℝ :=
  straightPhysicalCenterPotential a b θ (straightPhysicalPortCenter i)-
    θ (straightPhysicalCenter a b (straightPhysicalPortCenter i)) (straightPhysicalPort a b i)

noncomputable def straightPhysicalTreePotential (a b : ℤ) (θ : Vertex → Vertex → ℝ)
    (w : Vertex) : ℝ :=
  (∑ i : Fin 4,if w=straightPhysicalCenter a b i then straightPhysicalCenterPotential a b θ i else 0)+
  (∑ i : Fin 6,if w=straightPhysicalPort a b i then straightPhysicalPortPotential a b θ i else 0)

noncomputable def straightPhysicalTreePhase (a b : ℤ) (θ : Vertex → Vertex→ℝ) :=
  pairGauge θ (straightPhysicalTreePotential a b θ)
lemma straightPhysicalCenter_eq_iff (a b : ℤ) (i j : Fin 4) :
    straightPhysicalCenter a b i=straightPhysicalCenter a b j↔i=j :=
  ⟨fun h=>Sum.inr.inj (straightPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma straightPhysicalPort_eq_iff (a b : ℤ) (i j : Fin 6) :
    straightPhysicalPort a b i=straightPhysicalPort a b j↔i=j :=
  ⟨fun h=>Sum.inl.inj (straightPhysicalVertex_injective a b h),fun h=>h ▸ rfl⟩

lemma straightPhysicalCenter_ne_port (a b : ℤ) (i : Fin 4) (j : Fin 6) :
    straightPhysicalCenter a b i≠straightPhysicalPort a b j := by
  intro h
  have H := straightPhysicalVertex_injective a b
    (show straightPhysicalVertex a b (.inr i)=straightPhysicalVertex a b (.inl j) from h)
  cases H


lemma straightPhysicalTreePotential_center (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 4) :
    straightPhysicalTreePotential a b θ (straightPhysicalCenter a b i) =
      straightPhysicalCenterPotential a b θ i := by
  classical
  simp [straightPhysicalTreePotential,straightPhysicalCenter_eq_iff,straightPhysicalCenter_ne_port]

lemma straightPhysicalTreePotential_port (a b : ℤ) (θ : Vertex → Vertex→ℝ) (i : Fin 6) :
    straightPhysicalTreePotential a b θ (straightPhysicalPort a b i) =
      straightPhysicalPortPotential a b θ i := by
  classical
  have hn (i : Fin 6) (j : Fin 4) : straightPhysicalPort a b i≠straightPhysicalCenter a b j :=
    (straightPhysicalCenter_ne_port a b j i).symm
  simp [straightPhysicalTreePotential,straightPhysicalPort_eq_iff,hn]

lemma straightPhysicalTreePhase_center_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (hθ : ∀ u v,θ v u= -θ u v) (i j : Fin 4)
    (hl : lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)) :
    straightPhysicalTreePhase a b θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0 := by
  have H := hθ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)
  rw [straightPhysicalTreePhase,pairGauge,straightPhysicalTreePotential_center,straightPhysicalTreePotential_center]
  rw [straightPhysicalCenter_lace_iff] at hl
  fin_cases i <;> fin_cases j <;>
    simp_all [straightPhysicalCenterPotential] <;> linarith

theorem straightPhysicalTreePhase_port_zero (a b : ℤ) (θ : Vertex → Vertex→ℝ)
    (j : Fin 6) :
    straightPhysicalTreePhase a b θ (straightPhysicalCenter a b (straightPhysicalPortCenter j))
      (straightPhysicalPort a b j)=0 := by
  rw [straightPhysicalTreePhase,pairGauge,straightPhysicalTreePotential_center,straightPhysicalTreePotential_port]
  unfold straightPhysicalPortPotential
  ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end


section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the straight
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
four actual two-port contractions lower-bound both diagonal loads. -/
structure StraightScalarData where
  v : Fin 17 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs0 : v 3≤1/2
  hs5 : v 14≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h2a : (v 7)^2≤v 5
  h2b : (v 7)^2≤v 6
  h3a : (v 10)^2≤v 8
  h3b : (v 10)^2≤v 9
  h5a : (v 14)^2≤v 12
  h5b : (v 14)^2≤v 13

noncomputable def straightProd (v : Fin 17 → ℝ) : List (Fin 17) → ℝ
  | [] => 1
  | i::l => v i*straightProd v l

lemma straightProd_nonneg (d : StraightScalarData) (l : List (Fin 17)) : 0≤ straightProd d.v l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def straightCap (d : StraightScalarData) (i : Fin 17) : ℝ :=
  if i=3 ∨ i=14 then 1/2 else if i=0 then d.v i else 1

lemma straightCap_bound (d : StraightScalarData) (i : Fin 17) : d.v i≤ straightCap d i := by
  by_cases h : i=3 ∨ i=14
  · rw [straightCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs0
    · exact d.hs5
  · rw [straightCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma straightCap_nonneg (d : StraightScalarData) (i : Fin 17) : 0≤ straightCap d i :=
  (d.nonneg i).trans (straightCap_bound d i)

lemma straightProd_cap (d : StraightScalarData) (l : List (Fin 17)) :
    straightProd d.v l≤ straightProd (straightCap d) l := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih =>
    exact mul_le_mul (straightCap_bound d i) ih (straightProd_nonneg d l) (straightCap_nonneg d i)

lemma straightProduct_drop (d : StraightScalarData) (l q e : List (Fin 17)) (c : ℝ)
    (h : straightProd d.v l=straightProd d.v q*straightProd d.v e)
    (hc : straightProd (straightCap d) e≤c) :
    straightProd d.v l≤c*straightProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((straightProd_cap d e).trans hc) (straightProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma straightProduct_lower_replace (d : StraightScalarData) (l k c : List (Fin 17))
    (a m : Fin 17) (h : (d.v m)^2≤d.v a)
    (hl : straightProd d.v l=d.v a*straightProd d.v c)
    (hk : straightProd d.v k=(d.v m)^2*straightProd d.v c) :
    straightProd d.v k≤ straightProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (straightProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the straight-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem straightAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

lemma straightProd_append (v : Fin 17 → ℝ) (l r : List (Fin 17)) :
    straightProd v (l++r)=straightProd v l*straightProd v r := by
  induction l with
  | nil => simp [straightProd]
  | cons i l ih => simp [straightProd,ih,mul_assoc]

lemma straightProd_perm (v : Fin 17 → ℝ) {l r : List (Fin 17)} (h : l.Perm r) :
    straightProd v l=straightProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [straightProd,ih]
  | swap i j l => simp [straightProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

end Astra2.BenzenoidFourAdjacent

end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators

lemma starProd_append (v : Fin 16 → ℝ) (l r : List (Fin 16)) :
    starProd v (l++r)=starProd v l*starProd v r := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => simp [starProd,ih,mul_assoc]

lemma starProd_perm (v : Fin 16 → ℝ) {l r : List (Fin 16)} (h : l.Perm r) :
    starProd v l=starProd v r := by
  induction h with
  | nil => rfl
  | cons i h ih => simp [starProd,ih]
  | swap i j l => simp [starProd]; ring
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

def starPhaseCoeff (r : List (Fin 6 × ℤ)) (i : Fin 6) : ℤ :=
  ((r.filter fun p => p.1=i).map Prod.snd).sum

lemma starPhaseCoeff_append (l r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (l++r) i=starPhaseCoeff l i+starPhaseCoeff r i := by
  simp [starPhaseCoeff,List.filter_append,List.map_append,List.sum_append]

/-- Relation between literal signed angular words and their canonical
integer coefficient vector, useful as an independently checked
certificate normalization. -/
lemma starAngle_coeff_sum (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ r = ∑ i, (starPhaseCoeff r i:ℝ)*θ i := by
  induction r with
  | nil => simp [starAngle,starPhaseCoeff]
  | cons h r ih =>
    rcases h with ⟨j,k⟩
    have H (i : Fin 6) : starPhaseCoeff ((j,k)::r) i =
        (if j=i then k else 0)+starPhaseCoeff r i := by
      by_cases e : j=i <;> simp [starPhaseCoeff,e]
    rw [starAngle,ih]
    simp_rw [H,Int.cast_add,add_mul,Finset.sum_add_distrib]
    simp [Int.cast_ite,ite_mul,Finset.sum_ite_eq',eq_comm]

def starPhaseNorm (r : List (Fin 6 × ℤ)) : List (Fin 6 × ℤ) :=
  [(0,starPhaseCoeff r 0),(1,starPhaseCoeff r 1),(2,starPhaseCoeff r 2),
    (3,starPhaseCoeff r 3),(4,starPhaseCoeff r 4),(5,starPhaseCoeff r 5)]

lemma starPhaseNorm_coeff (r : List (Fin 6 × ℤ)) (i : Fin 6) :
    starPhaseCoeff (starPhaseNorm r) i=starPhaseCoeff r i := by
  fin_cases i <;> simp [starPhaseCoeff,starPhaseNorm]

lemma starAngle_norm (θ : Fin 6 → ℝ) (r : List (Fin 6 × ℤ)) :
    starAngle θ (starPhaseNorm r)=starAngle θ r := by
  rw [starAngle_coeff_sum,starAngle_coeff_sum]
  simp only [starPhaseNorm_coeff]

lemma starAngle_append (θ : Fin 6 → ℝ) (l r : List (Fin 6 × ℤ)) :
    starAngle θ (l++r)=starAngle θ l+starAngle θ r := by
  induction l with
  | nil => simp [starAngle]
  | cons h l ih =>
    rcases h with ⟨i,j⟩
    simp [starAngle,ih,add_assoc]

structure StarRawKey where
  scalar : List (Fin 16)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def starRawKeyCompare (a b : StarRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StarRawTerm where
  coeff : ℤ
  key : StarRawKey
  deriving DecidableEq

def starRawNorm (t : StarRawTerm) : StarRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def starRawEval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) : ℂ :=
  (t.coeff:ℂ)*((starProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma starRawNorm_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (t : StarRawTerm) :
    starRawEval v θ (starRawNorm t)=starRawEval v θ t := by
  unfold starRawEval starRawNorm
  dsimp only
  rw [starProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def starRawMul (p q : StarRawTerm) : StarRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma starRawMul_eval (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (p q : StarRawTerm) :
    starRawEval v θ (starRawMul p q)=starRawEval v θ p*starRawEval v θ q := by
  unfold starRawEval starRawMul
  dsimp only
  rw [starProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped BigOperators
structure StraightRawKey where
  scalar : List (Fin 17)
  angle : List (Fin 6 × ℤ)
  deriving DecidableEq

def straightRawKeyCompare (a b : StraightRawKey) : Ordering :=
  match compare a.scalar b.scalar with
  | .eq => compare (a.angle.map Prod.snd) (b.angle.map Prod.snd)
  | o => o

structure StraightRawTerm where
  coeff : ℤ
  key : StraightRawKey
  deriving DecidableEq

def straightRawNorm (t : StraightRawTerm) : StraightRawTerm :=
  ⟨t.coeff,⟨t.key.scalar.mergeSort (fun a b => decide (a ≤ b)),starPhaseNorm t.key.angle⟩⟩

noncomputable def straightRawEval (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (t : StraightRawTerm) : ℂ :=
  (t.coeff:ℂ)*((straightProd v t.key.scalar:ℝ):ℂ)*phase (starAngle θ t.key.angle)

lemma straightRawNorm_eval (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (t : StraightRawTerm) :
    straightRawEval v θ (straightRawNorm t)=straightRawEval v θ t := by
  unfold straightRawEval straightRawNorm
  dsimp only
  rw [straightProd_perm v (List.mergeSort_perm _ _),starAngle_norm]

def straightRawMul (p q : StraightRawTerm) : StraightRawTerm :=
  ⟨p.coeff*q.coeff,⟨p.key.scalar++q.key.scalar,p.key.angle++q.key.angle⟩⟩

lemma straightRawMul_eval (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) (p q : StraightRawTerm) :
    straightRawEval v θ (straightRawMul p q)=straightRawEval v θ p*straightRawEval v θ q := by
  unfold straightRawEval straightRawMul
  dsimp only
  rw [straightProd_append,starAngle_append,phase_add]
  push_cast
  ring

end Astra2.BenzenoidFourAdjacent
end



section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
noncomputable def straightPhysicalUngaugedMatrix (v : Fin 17 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 10) (Fin 10) ℂ := !![(1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0;
Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0;
0 , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ []));
Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0;
0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,1]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ []) , (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ [(1,1)]) , (-1:ℂ)*((straightProd v [0,0,3]:ℝ):ℂ)*phase (starAngle θ [(0,1)]) , 0 , 0 , 0;
0 , 0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ [(1,-1)]) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,4]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,5]:ℝ):ℂ)*phase (starAngle θ []) , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,7]:ℝ):ℂ)*phase (starAngle θ [(2,1)])) , 0 , 0;
0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , (-1:ℂ)*((straightProd v [0,0,3]:ℝ):ℂ)*phase (starAngle θ [(0,-1)]) , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,2]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,8]:ℝ):ℂ)*phase (starAngle θ []) , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,10]:ℝ):ℂ)*phase (starAngle θ [(3,1)])) , 0;
0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,7]:ℝ):ℂ)*phase (starAngle θ [(2,-1)])) , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,6]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,12]:ℝ):ℂ)*phase (starAngle θ []) , 0 , (-1:ℂ)*((straightProd v [0,0,14]:ℝ):ℂ)*phase (starAngle θ [(5,1)]);
Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0 , 0 , Complex.I*((-1:ℂ)*((straightProd v [0,0,10]:ℝ):ℂ)*phase (starAngle θ [(3,-1)])) , 0 , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,9]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ []) , (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ [(4,1)]);
0 , 0 , Complex.I*((1:ℂ)*((straightProd v [0]:ℝ):ℂ)*phase (starAngle θ [])) , 0 , 0 , 0 , 0 , (-1:ℂ)*((straightProd v [0,0,14]:ℝ):ℂ)*phase (starAngle θ [(5,-1)]) , (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ [(4,-1)]) , (1:ℂ)*((straightProd v []:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,11]:ℝ):ℂ)*phase (starAngle θ []) + (1:ℂ)*((straightProd v [0,0,13]:ℝ):ℂ)*phase (starAngle θ [])]
end Astra2.BenzenoidFourAdjacent

end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
def straightPhysicalRetainedOrder : Fin 10 → Fin 6⊕Fin 4 :=
  ![.inr 0,.inr 1,.inr 2,.inr 3,.inl 0,.inl 1,.inl 2,.inl 3,.inl 4,.inl 5]
lemma straightPhysicalRetainedOrder_bijective : Function.Bijective straightPhysicalRetainedOrder := by decide +kernel
noncomputable def straightPhysicalRetainedEquiv : Fin 10≃(Fin 6⊕Fin 4) :=
  Equiv.ofBijective _ straightPhysicalRetainedOrder_bijective
noncomputable def straightPhysicalScalarSector (v : Fin 17 → ℝ) (φ : Fin 6 → ℝ) : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![(((v 0)^2*v 1:ℝ):ℂ),(-(((v 0)^2*v 3:ℝ):ℂ))*phase (φ 0);(-(((v 0)^2*v 3:ℝ):ℂ))*phase (-φ 0),(((v 0)^2*v 2:ℝ):ℂ)],!![(((v 0)^2*v 4:ℝ):ℂ),((((v 0)^2*v 4:ℝ):ℂ))*phase (φ 1);((((v 0)^2*v 4:ℝ):ℂ))*phase (-φ 1),(((v 0)^2*v 4:ℝ):ℂ)],!![(((v 0)^2*v 5:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 7:ℝ):ℂ))*phase (φ 2);(-Complex.I*(((v 0)^2*v 7:ℝ):ℂ))*phase (-φ 2),(((v 0)^2*v 6:ℝ):ℂ)],!![(((v 0)^2*v 8:ℝ):ℂ),(-Complex.I*(((v 0)^2*v 10:ℝ):ℂ))*phase (φ 3);(-Complex.I*(((v 0)^2*v 10:ℝ):ℂ))*phase (-φ 3),(((v 0)^2*v 9:ℝ):ℂ)],!![(((v 0)^2*v 11:ℝ):ℂ),((((v 0)^2*v 11:ℝ):ℂ))*phase (φ 4);((((v 0)^2*v 11:ℝ):ℂ))*phase (-φ 4),(((v 0)^2*v 11:ℝ):ℂ)],!![(((v 0)^2*v 12:ℝ):ℂ),(-(((v 0)^2*v 14:ℝ):ℂ))*phase (φ 5);(-(((v 0)^2*v 14:ℝ):ℂ))*phase (-φ 5),(((v 0)^2*v 13:ℝ):ℂ)]]

/-- The true original retained physical block plus all six sector
increments, before any elimination of the mixed-colour center block. -/
noncomputable def straightPhysicalLoadRetained (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ (straightPhysicalVertex a b) t+∑ i,straightPhysicalLiftSector i (S i)

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_0 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 0 j = (straightPhysicalUngaugedMatrix v φ) 0 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_1 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 1 j = (straightPhysicalUngaugedMatrix v φ) 1 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_2 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 2 j = (straightPhysicalUngaugedMatrix v φ) 2 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_3 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 3 j = (straightPhysicalUngaugedMatrix v φ) 3 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_4 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 4 j = (straightPhysicalUngaugedMatrix v φ) 4 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_5 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 5 j = (straightPhysicalUngaugedMatrix v φ) 5 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_6 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 6 j = (straightPhysicalUngaugedMatrix v φ) 6 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_7 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 7 j = (straightPhysicalUngaugedMatrix v φ) 7 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_rowV2_8 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 8 j = (straightPhysicalUngaugedMatrix v φ) 8 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
theorem straightPhysicalLoadRetained_scalar_rowV2_9 {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ) (j : Fin 10) :
    ((straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv) 9 j = (straightPhysicalUngaugedMatrix v φ) 9 j := by
  classical
  have he (j k : Fin 6⊕Fin 4) := straightPhysical_global_edge_iff_lace hC j k
  have heCC (i j : Fin 4) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) := he (.inr i) (.inr j)
  have heCP (i : Fin 4) (j : Fin 6) : IsEdge H (straightPhysicalCenter a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalCenter a b i) (straightPhysicalPort a b j) := he (.inr i) (.inl j)
  have hePC (i : Fin 6) (j : Fin 4) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) := he (.inl i) (.inr j)
  have hePP (i j : Fin 6) : IsEdge H (straightPhysicalPort a b i) (straightPhysicalPort a b j) ↔
      lace (straightPhysicalPort a b i) (straightPhysicalPort a b j) := he (.inl i) (.inl j)
  have hP (k : Fin 6) : θ (straightPhysicalPort a b k) (straightPhysicalCenter a b (straightPhysicalPortCenter k))=0 := by
    rw [hθ,hgP,neg_zero]
  have hPC (i : Fin 6) (j : Fin 4) :
      lace (straightPhysicalPort a b i) (straightPhysicalCenter a b j) ↔ straightPhysicalPortCenter i=j :=
    ⟨fun h=>(straightPhysicalPort_center_lace_iff a b i j).mp (lace_symm h),
      fun h=>lace_symm ((straightPhysicalPort_center_lace_iff a b i j).mpr h)⟩
  have hCPlit0 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 0)=0 := hgP 0
  have hPClit0 : θ (straightPhysicalPort a b 0) (straightPhysicalCenter a b 1)=0 := hP 0
  have hCPlit1 : θ (straightPhysicalCenter a b 3) (straightPhysicalPort a b 1)=0 := hgP 1
  have hPClit1 : θ (straightPhysicalPort a b 1) (straightPhysicalCenter a b 3)=0 := hP 1
  have hCPlit2 : θ (straightPhysicalCenter a b 1) (straightPhysicalPort a b 2)=0 := hgP 2
  have hPClit2 : θ (straightPhysicalPort a b 2) (straightPhysicalCenter a b 1)=0 := hP 2
  have hCPlit3 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 3)=0 := hgP 3
  have hPClit3 : θ (straightPhysicalPort a b 3) (straightPhysicalCenter a b 2)=0 := hP 3
  have hCPlit4 : θ (straightPhysicalCenter a b 0) (straightPhysicalPort a b 4)=0 := hgP 4
  have hPClit4 : θ (straightPhysicalPort a b 4) (straightPhysicalCenter a b 0)=0 := hP 4
  have hCPlit5 : θ (straightPhysicalCenter a b 2) (straightPhysicalPort a b 5)=0 := hgP 5
  have hPClit5 : θ (straightPhysicalPort a b 5) (straightPhysicalCenter a b 2)=0 := hP 5
  have hc01 := hgC 0 1 ((straightPhysicalCenter_lace_iff a b 0 1).mpr (by decide))
  have hc03 := hgC 0 3 ((straightPhysicalCenter_lace_iff a b 0 3).mpr (by decide))
  have hc23 := hgC 2 3 ((straightPhysicalCenter_lace_iff a b 2 3).mpr (by decide))
  have hc10 := hgC 1 0 ((straightPhysicalCenter_lace_iff a b 1 0).mpr (by decide))
  have hc30 := hgC 3 0 ((straightPhysicalCenter_lace_iff a b 3 0).mpr (by decide))
  have hc32 := hgC 3 2 ((straightPhysicalCenter_lace_iff a b 3 2).mpr (by decide))
  fin_cases j <;>
    simp [straightPhysicalLoadRetained,straightPhysicalRetainedEquiv,straightPhysicalRetainedOrder,
      straightPhysicalScalarSector,straightPhysicalLiftSector,straightPhysicalTerminalLift,straightPhysicalEnds,
      physicalShift,physicalAdj,straightPhysicalVertex,he,heCC,heCP,hePC,hePP,straightPhysicalCenter_lace_iff,
      straightPhysicalPort_center_lace_iff,straightPhysicalPortCenter,
      straightPhysical_ports_no_lace,
      hPC,phaseZ,phase,starAngle,straightProd,Matrix.add_apply,Matrix.sum_apply,Matrix.one_apply,
      Fin.sum_univ_six,straightPhysicalUngaugedMatrix,hgP,hP,hCPlit0,hPClit0,hCPlit1,hPClit1,hCPlit2,hPClit2,hCPlit3,hPClit3,hCPlit4,hPClit4,hCPlit5,hPClit5,hc01,hc03,hc23,hc10,hc30,hc32] <;>
    push_cast <;> ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidFourAdjacent
theorem straightPhysicalLoadRetained_scalar_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (v : Fin 17→ℝ) (φ : Fin 6→ℝ)
    :
    (straightPhysicalLoadRetained H a b θ (v 0) (straightPhysicalScalarSector v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv = straightPhysicalUngaugedMatrix v φ := by
  ext i j
  fin_cases i
  · exact straightPhysicalLoadRetained_scalar_rowV2_0 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_1 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_2 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_3 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_4 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_5 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_6 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_7 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_8 hC θ hθ hgC hgP v φ j
  · exact straightPhysicalLoadRetained_scalar_rowV2_9 hC θ hθ hgC hgP v φ j
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder BigOperators
open Matrix Astra2.BenzenoidFourAdjacent

/-- Exact full original retained block, including every physical
mixed-colour edge. Only the six external interior blocks are eliminated. -/
theorem rootAny_loadedStraightPhysicalGlobal_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (r : Vertex → ℝ)
    (hc : ∀ k,unloadedAt W r (straightPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (straightPhysicalPort a b k)) (t : ℝ) :
    loadedShift H θ W r (rootAny_straightPhysicalGlobalPhysicalVertex p) t =
      Matrix.fromBlocks (Matrix.blockDiagonal' (fun i=>rootAny_loadedStraightPhysicalD p i θ W r t))
        (rootAny_straightPhysicalGlobalB p θ t) (rootAny_straightPhysicalGlobalC p θ t) (physicalShift H θ (straightPhysicalVertex a b) t) := by
  classical
  have hcore (k : Fin 6 ⊕ Fin 4) : unloadedAt W r (rootAny_straightPhysicalGlobalPhysicalVertex p (.inr k)) := by
    rcases k with k|k
    · exact hport k
    · exact hc k
  ext u v
  rcases u with ⟨i,u⟩|u <;> rcases v with ⟨j,v⟩|v
  · by_cases h : i=j
    · subst j
      rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_eq,rootAny_loadedStraightPhysicalD,
        loadedShift_as_weighted,loadedShift_as_weighted]
      simp only [WeightedDet.weightedPhaseMatrix,rootAny_straightPhysicalGlobalPhysicalVertex]
      by_cases he : u=v
      · subst v; simp
      · have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_straightPhysicalInterior p j)≠Sigma.mk i v := by
          intro h; exact he (Sigma.mk.inj_iff.mp h).2.eq
        simp [he,hh,rootAny_straightPhysical_internal_edge_iff p i u v.val]
    · rw [Matrix.fromBlocks_apply₁₁,Matrix.blockDiagonal'_apply_ne
        (fun k : Fin 6=>rootAny_loadedStraightPhysicalD p k θ W r t) u v h,loadedShift_as_weighted]
      have he : ¬IsEdge H u.val v.val := rootAny_straightPhysical_internal_cross_noedge p i j h u v
      have hh : (Sigma.mk i u : Σ j : Fin 6,rootAny_straightPhysicalInterior p j)≠Sigma.mk j v :=
        fun e=>h (congrArg Sigma.fst e)
      simp [WeightedDet.weightedPhaseMatrix,rootAny_straightPhysicalGlobalPhysicalVertex,he,hh]
  · rw [loaded_unloaded_col H θ W r _ t _ _ (hcore v)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    rfl
  · rw [loaded_unloaded_row H θ W r _ t _ _ (hcore u)]
    by_cases h : IsEdge H (straightPhysicalVertex a b u) (straightPhysicalVertex a b v) <;>
      simp [physicalShift,physicalAdj,rootAny_straightPhysicalGlobalPhysicalVertex,Matrix.one_apply,h]


theorem rootAny_loadedStraightPhysicalGlobalSchur_sum {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    rootAny_straightPhysicalGlobalC p θ t*(Matrix.blockDiagonal' (fun i=>rootAny_loadedStraightPhysicalD p i θ W r t))⁻¹*rootAny_straightPhysicalGlobalB p θ t =
      -((∑ i : Fin 6,straightPhysicalLiftSector i (rootAny_loadedStraightPhysicalS p i θ W r t)) : Matrix (Fin 6 ⊕ Fin 4) (Fin 6 ⊕ Fin 4) ℂ) := by
  classical
  have hD (i : Fin 6) : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [schur_dependent_block_sum _ _ _ hD,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [rootAny_straightPhysicalGlobalC_colBlock p i θ hθ t,rootAny_straightPhysicalGlobalB_rowBlock p i θ t,straightPhysicalExtend_sector_mul]
  rw [←straightPhysicalLiftSector_neg,rootAny_loadedStraightPhysicalS_eq]
  congr 1
  simp [Matrix.neg_mul]


theorem rootAny_loaded_straightPhysical_full_det_factorization {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (θ : Vertex → Vertex → ℝ)
    (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u)
    (hc : ∀ k,unloadedAt W r (straightPhysicalCenter a b k))
    (hport : ∀ k,unloadedAt W r (straightPhysicalPort a b k)) (t : ℝ) :
    (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).det =
      (∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i θ W r t).det)*
        (straightPhysicalLoadRetained H a b θ t (fun i=>rootAny_loadedStraightPhysicalS p i θ W r t)).det := by
  classical
  have hg' : (loadedShift H θ W r (Subtype.val : verts H → Vertex) t).submatrix
      (rootAny_straightPhysicalGlobalEquiv p) (rootAny_straightPhysicalGlobalEquiv p)=loadedShift H θ W r (rootAny_straightPhysicalGlobalPhysicalVertex p) t := by
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    have hh : (rootAny_straightPhysicalGlobalEquiv p u).val=rootAny_straightPhysicalGlobalPhysicalVertex p u := rfl
    have hh' : (rootAny_straightPhysicalGlobalEquiv p v).val=rootAny_straightPhysicalGlobalPhysicalVertex p v := rfl
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,hh,hh',(rootAny_straightPhysicalGlobalEquiv p).injective.eq_iff]
  rw [←Matrix.det_submatrix_equiv_self (rootAny_straightPhysicalGlobalEquiv p),hg',
    rootAny_loadedStraightPhysicalGlobal_fromBlocks p θ hθ W r hc hport t]
  have hD (i : Fin 6) : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [det_sector_schur _ _ _ _ (block_diagonal_isUnit _ hD),det_dependent_block_diagonal,
    rootAny_loadedStraightPhysicalGlobalSchur_sum p θ hθ W hW r hr t,sub_neg_eq_add,straightPhysicalLoadRetained]



end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidFourAdjacent
open scoped Matrix ComplexOrder BigOperators
/-- The only remaining scalar hypothesis is the original ten-vertex
determinant under the exact normalized physical cone and its two genuine
PSD polynomial substitutions. -/
def straightPhysicalScalarAlignClaim : Prop :=
  ∀ (d : StraightScalarData) (φ : Fin 6→ℝ),
    d.v 1*d.v 2=d.v 15+(d.v 3)^2 →
    d.v 12*d.v 13=d.v 16+(d.v 14)^2 →
    (straightPhysicalUngaugedMatrix d.v φ).det.re≤(straightPhysicalUngaugedMatrix d.v 0).det.re

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end



section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Eliminate an arbitrary finite genuine complement of two retained
vertices. Unlike the same-colour star special case, the original
retained block may contain mixed colours and angular retained edges. -/
def anyRetainedOutsideA {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inl j)) (fun j=>e (.inl j))
def anyRetainedOutsideB {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inl j)) (fun j=>e (.inr j))
def anyRetainedOutsideC {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inr j)) (fun j=>e (.inl j))
def anyRetainedOutsideD {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  O.submatrix (fun j=>e (.inr j)) (fun j=>e (.inr j))

noncomputable def anyRetainedOutsideLoad {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :=
  anyRetainedOutsideA e O-1-anyRetainedOutsideB e O*(anyRetainedOutsideD e O)⁻¹*anyRetainedOutsideC e O

def anyRetainedLift {ι κ : Type*} (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  (Matrix.fromBlocks T (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) (0 : Matrix κ κ ℂ)).submatrix e.symm e.symm

lemma anyRetained_outside_reindex {ι κ : Type*} (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ) :
    O.submatrix e e=Matrix.fromBlocks (anyRetainedOutsideA e O) (anyRetainedOutsideB e O)
      (anyRetainedOutsideC e O) (anyRetainedOutsideD e O) := by
  ext j k
  rcases j with j|j <;> rcases k with k|k <;> rfl

lemma anyRetained_lift_reindex {ι κ : Type*} (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (anyRetainedLift e T).submatrix e e=
      Matrix.fromBlocks T (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) (0 : Matrix κ κ ℂ) := by
  ext j k
  simp [anyRetainedLift,Matrix.submatrix_apply]

theorem anyRetained_outside_det_factor {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (O : Matrix ι ι ℂ)
    (hd : IsUnit (anyRetainedOutsideD e O).det) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    (O+anyRetainedLift e T).det=
      (anyRetainedOutsideD e O).det*(1+T+anyRetainedOutsideLoad e O).det := by
  letI : Invertible (anyRetainedOutsideD e O) := Matrix.invertibleOfIsUnitDet _ hd
  rw [←Matrix.det_submatrix_equiv_self e]
  have he : (O+anyRetainedLift e T).submatrix e e=
      O.submatrix e e+(anyRetainedLift e T).submatrix e e := by rfl
  rw [he,anyRetained_outside_reindex,anyRetained_lift_reindex,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  congr 2
  unfold anyRetainedOutsideLoad
  abel

theorem anyRetained_outsideD_det_positive {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (O : Matrix ι ι ℂ) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if c j=c k then O j k else -O j k) :
    0<(anyRetainedOutsideD e O).det := by
  let f : κ→ι := fun j=>e (.inr j)
  let D := O.submatrix f f
  have H := ((Matrix.PosDef.one : (1:Matrix ι ι ℂ).PosDef).add_posSemidef
    Matrix.PosSemidef.one).add_posSemidef hacc
  rw [add_comm (1+1) _,sub_add_cancel] at H
  have hf : Function.Injective f := fun j k h=>Sum.inr.inj (e.injective h)
  have H' := H.submatrix (e:=f) hf
  have he : (O+Oᴴ).submatrix f f=D+Dᴴ := by ext j k;rfl
  rw [he] at H'
  exact accretive_colour_det_positive D (c ∘ f) H' (fun j k=>hcol (f j) (f k))

/-- The actual complementary Schur load retains its accretive Hermitian
part and bipartite signature, even if the complement has arbitrary
finite size, phases, and mixed original colours. -/
theorem anyRetained_outside_load_signature {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (O : Matrix ι ι ℂ) (hacc : (O+Oᴴ-(1+1)).PosSemidef)
    (hcol : ∀ j k,star (O k j)=if c j=c k then O j k else -O j k) :
    let T := anyRetainedOutsideLoad e O
    (T+Tᴴ).PosSemidef ∧
      ∀ j k : Fin 2, star (T k j)=
        if c (e (.inl j))=c (e (.inl k)) then T j k else -T j k := by
  classical
  let A := anyRetainedOutsideA e O
  let B := anyRetainedOutsideB e O
  let C := anyRetainedOutsideC e O
  let D := anyRetainedOutsideD e O
  let M := Matrix.fromBlocks A B C D
  let N := Matrix.fromBlocks (A-1) B C D
  let F : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ :=
    Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 1
  have he : (O+Oᴴ-(1+1)).submatrix e e=M+Mᴴ-(1+1) := by
    have H := anyRetained_outside_reindex e O
    change O.submatrix e e=M at H
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,
      Matrix.one_apply,e.injective.eq_iff]
    rw [←show M j k=O (e j) (e k) from congrFun (congrFun H.symm j) k,
      ←show M k j=O (e k) (e j) from congrFun (congrFun H.symm k) j]
  have hM : (M+Mᴴ-(1+1)).PosSemidef := by
    have H := hacc.submatrix e
    rwa [he] at H
  have hF : F.PosSemidef := by
    let L : (Fin 2⊕κ)→ℂ := Sum.elim (fun _=>0) (fun _=>1)
    have hL : F=Matrix.diagonal L := by
      ext j k
      rcases j with j|j <;> rcases k with k|k <;> simp [F,L,Matrix.diagonal_apply,Matrix.one_apply]
    rw [hL]
    exact Matrix.PosSemidef.diagonal (fun j=>by rcases j with j|j <;> simp [L])
  have hN : (N+Nᴴ).PosSemidef := by
    have H := hM.add (hF.add hF)
    have heN : M+Mᴴ-(1+1)+(F+F)=N+Nᴴ := by
      ext j k
      rcases j with j|j <;> rcases k with k|k
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
      · by_cases heq : j=k <;>
          simp [M,N,F,Matrix.add_apply,Matrix.sub_apply,Matrix.conjTranspose_apply,Matrix.one_apply,heq,eq_comm] <;> ring
    rwa [heN] at H
  have hD : IsUnit D.det := isUnit_iff_ne_zero.mpr (ne_of_gt (anyRetained_outsideD_det_positive e c O hacc hcol))
  let T := anyRetainedOutsideLoad e O
  have hT : (T+Tᴴ).PosSemidef :=
    accretive_schur_hermitianPart (A-1) B C D hD hN
  let cm : Fin 2→Bool := fun j=>c (e (.inl j))
  let cn : κ→Bool := fun j=>c (e (.inr j))
  have ha (j k : Fin 2) :
      star ((A-1) k j)=if cm j=cm k then (A-1) j k else -(A-1) j k := by
    have H := hcol (e (.inl j)) (e (.inl k))
    change star (A k j)=if cm j=cm k then A j k else -A j k at H
    by_cases h : j=k
    · subst k
      simp only [if_pos rfl] at H ⊢
      simp [Matrix.sub_apply,Matrix.one_apply,H,star_sub]
    · have h' : k≠j := Ne.symm h
      simp only [Matrix.sub_apply,Matrix.one_apply_ne h,Matrix.one_apply_ne h',sub_zero]
      exact H
  have hb (j : κ) (k : Fin 2) :
      star (B k j)=if cn j=cm k then C j k else -C j k :=
    hcol (e (.inr j)) (e (.inl k))
  have hc (j : Fin 2) (k : κ) :
      star (C k j)=if cm j=cn k then B j k else -B j k :=
    hcol (e (.inl j)) (e (.inr k))
  have hd (j k : κ) :
      star (D k j)=if cn j=cn k then D j k else -D j k :=
    hcol (e (.inr j)) (e (.inr k))
  have hform : Tᴴ=colourSignature cm*T*colourSignature cm :=
    schur_colour_signature (A-1) B C D cm cn hD
      (colour_signature_adjoint_rect cm cm _ _ ha)
      (colour_signature_adjoint_rect cn cm C B hb)
      (colour_signature_adjoint_rect cm cn B C hc)
      (colour_signature_adjoint_rect cn cn D D hd)
  refine ⟨hT,fun j k=>?_⟩
  change Tᴴ j k=_
  rw [hform,colour_signature_rect]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Precisely the accretive and bipartite signature assumptions
preserved by eliminating arbitrary original retained complements. -/
def AnyPhysicalLoadValid (c : Fin 2→Bool) (S : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (S+Sᴴ).PosSemidef ∧
    ∀ j k : Fin 2, star (S k j)=if c j=c k then S j k else -S j k

theorem anyPhysicalLoad_same_psd (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (hc : c 0=c 1) : T.PosSemidef := by
  have hHerm : T.IsHermitian := by
    ext j k
    have hh : c j=c k := by fin_cases j <;> fin_cases k <;> simp_all
    exact (hT.2 j k).trans (if_pos hh)
  have H := hT.1
  rw [hHerm.eq] at H
  have H' := H.smul (show 0≤(1/2:ℝ) by norm_num)
  have he : (1/2:ℝ) • (T+T)=T := by
    ext j k
    simp [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul]
    ring
  rwa [he] at H'

theorem anyPhysicalLoad_diagonal_nonneg (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (j : Fin 2) : 0≤T j j := by
  have H := hT.1.diag_nonneg (i:=j)
  have hh := hT.2 j j
  rw [if_pos rfl] at hh
  change 0 ≤ T j j+star (T j j) at H
  rw [hh] at H
  have Hre := (RCLike.nonneg_iff.mp H).1
  have Him := (RCLike.nonneg_iff.mp H).2
  change 0 ≤ (T j j+T j j).re at Hre
  change (T j j+T j j).im=0 at Him
  rw [Complex.add_re] at Hre
  rw [Complex.add_im] at Him
  apply RCLike.nonneg_iff.mpr
  constructor
  · change 0≤(T j j).re
    linarith only [Hre]
  · change (T j j).im=0
    linarith only [Him]

theorem anyPhysicalLoad_cross_skew (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (hc : c 0≠c 1) :
    (∀ j,0≤T j j) ∧ star (T 1 0)= -T 0 1 :=
  ⟨anyPhysicalLoad_diagonal_nonneg c T hT,(hT.2 0 1).trans (if_neg hc)⟩

lemma anyRetainedPhysicalShift_hermitianPart {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) :
    physicalShift H θ f t+(physicalShift H θ f t)ᴴ=(1+1 : Matrix ι ι ℂ) := by
  have hh := physicalAdj_hermitian H θ hθ f
  have hI : star (Complex.I*(t:ℂ))=-(Complex.I*(t:ℂ)) := by
    simp [Complex.star_def,Complex.conj_I]
  unfold physicalShift
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,hh.eq,hI,neg_smul]
  simp only [Matrix.conjTranspose_one]
  abel

lemma anyRetainedPhysicalShift_colour {ι : Type*} [DecidableEq ι]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (j k : ι) :
    star (physicalShift H θ f t k j)=if (f j).2.2=(f k).2.2
      then physicalShift H θ f t j k else -physicalShift H θ f t j k := by
  have h := (physicalAdj_hermitian H θ hθ f).apply j k
  by_cases hc : (f j).2.2=(f k).2.2
  · rw [if_pos hc]
    simp [physicalShift,physicalAdj_same_color H θ f _ _ hc,
      physicalAdj_same_color H θ f _ _ hc.symm,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,eq_comm]
  · rw [if_neg hc]
    have hn : j≠k := fun e=>hc (congrArg (fun x=>(f x).2.2) e)
    simp [physicalShift,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,hn,Ne.symm hn,
      star_add,star_mul,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,h] <;> ring

noncomputable def anyRetainedSelector {ι κ : Type*} (e : Fin 2⊕κ≃ι) : Matrix (Fin 2) ι ℂ := by
  classical
  exact fun i j=>if e.symm j=Sum.inl i then 1 else 0

lemma anyRetained_lift_gram {ι κ : Type*}
    (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift e T=(anyRetainedSelector e)ᴴ*T*(anyRetainedSelector e) := by
  classical
  ext i j
  have hF (i : ι) (k : Fin 2) :
      (anyRetainedSelector e)ᴴ i k=(if e.symm i=Sum.inl k then 1 else 0) := by
    change star (if e.symm i=Sum.inl k then (1:ℂ) else 0)=_
    split_ifs <;> simp
  simp only [Matrix.mul_apply,Fin.sum_univ_two,hF,anyRetainedLift,Matrix.submatrix_apply]
  cases hi : e.symm i with
  | inl a =>
    cases hj : e.symm j with
    | inl b => fin_cases a <;> fin_cases b <;> simp [anyRetainedSelector,hi,hj]
    | inr b => fin_cases a <;> simp [anyRetainedSelector,hi,hj]
  | inr a =>
    cases hj : e.symm j with
    | inl b => fin_cases b <;> simp [anyRetainedSelector,hi,hj]
    | inr b => simp [anyRetainedSelector,hi,hj]

lemma anyRetained_lift_hermitianPart {ι κ : Type*}
    (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift e T+(anyRetainedLift e T)ᴴ=anyRetainedLift e (T+Tᴴ) := by
  rw [anyRetained_lift_gram e T,anyRetained_lift_gram e (T+Tᴴ)]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

lemma anyRetained_lift_hermitianPart_psd {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (e : Fin 2⊕κ≃ι) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : (T+Tᴴ).PosSemidef) :
    (anyRetainedLift e T+(anyRetainedLift e T)ᴴ).PosSemidef := by
  rw [anyRetained_lift_hermitianPart,anyRetained_lift_gram]
  exact hT.conjTranspose_mul_mul_same (anyRetainedSelector e)

lemma anyRetained_lift_colour {ι κ : Type*} (e : Fin 2⊕κ≃ι) (c : ι→Bool)
    (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : ∀ j k : Fin 2,star (T k j)=if c (e (.inl j))=c (e (.inl k)) then T j k else -T j k)
    (j k : ι) :
    star (anyRetainedLift e T k j)=if c j=c k then anyRetainedLift e T j k else -anyRetainedLift e T j k := by
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  rcases j with j|j <;> rcases k with k|k
  · simpa [anyRetainedLift,Matrix.submatrix_apply] using hT j k
  · simp [anyRetainedLift,Matrix.submatrix_apply]
  · simp [anyRetainedLift,Matrix.submatrix_apply]
  · simp [anyRetainedLift,Matrix.submatrix_apply]

/-- Every intermediate substitution on genuine original sector endpoints
keeps the complete retained block accretive and colour-signed. No
same-colour assumption on the entire retained graph is made. -/
theorem anyRetainedPhysicalCore_valid {ι κ η : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq κ]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (e : η→(Fin 2⊕κ≃ι))
    (S : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun j=>(f (e i (.inl j))).2.2) (S i)) :
    let O := physicalShift H θ f t+∑ i,anyRetainedLift (e i) (S i)
    (O+Oᴴ-(1+1)).PosSemidef ∧
      ∀ j k,star (O k j)=if (f j).2.2=(f k).2.2 then O j k else -O j k := by
  classical
  let L : η→Matrix ι ι ℂ := fun i=>anyRetainedLift (e i) (S i)
  have hSet (u : Finset η) : (∑ i∈u,(L i+(L i)ᴴ)).PosSemidef := by
    induction u using Finset.induction_on with
    | empty => simpa using (Matrix.PosSemidef.zero : (0 : Matrix ι ι ℂ).PosSemidef)
    | @insert i u hi ih =>
      rw [Finset.sum_insert hi]
      exact (anyRetained_lift_hermitianPart_psd (e i) (S i) (hS i).1).add ih
  have hL : (∑ i,(L i+(L i)ᴴ)).PosSemidef := hSet Finset.univ
  refine ⟨?_,?_⟩
  · have he : (physicalShift H θ f t+∑ i,L i)+(physicalShift H θ f t+∑ i,L i)ᴴ-(1+1)=
        ∑ i,(L i+(L i)ᴴ) := by
      rw [Matrix.conjTranspose_add,Matrix.conjTranspose_sum,Finset.sum_add_distrib]
      have h := anyRetainedPhysicalShift_hermitianPart H θ hθ f t
      calc
        _ = (physicalShift H θ f t+(physicalShift H θ f t)ᴴ)-(1+1)+(∑ i,L i)+(∑ i,(L i)ᴴ) := by abel
        _ = _ := by rw [h]; abel
    change ((physicalShift H θ f t+∑ i,L i)+(physicalShift H θ f t+∑ i,L i)ᴴ-(1+1)).PosSemidef
    rwa [he]
  · intro j k
    change star ((physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) k j)=
      if (f j).2.2=(f k).2.2 then (physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) j k
      else -(physicalShift H θ f t+∑ i : η,L i : Matrix ι ι ℂ) j k
    have hC := anyRetainedPhysicalShift_colour H θ hθ f t j k
    have hT (i : η) : star (L i k j)=if (f j).2.2=(f k).2.2 then L i j k else -L i j k :=
      anyRetained_lift_colour (e i) (fun u=>(f u).2.2) (S i) (hS i).2 j k
    simp only [Matrix.add_apply,Matrix.sum_apply,star_add,star_sum,hC,hT]
    split_ifs
    · rfl
    · rw [Finset.sum_neg_distrib]
      ring
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- An actual four-edge path with three internal centers and two
terminal vertices of the same colour. Independent nonnegative endpoint
amplitudes and a phase on the first bond are retained. -/
noncomputable def tripleChainB (x y φ : ℝ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![Complex.I*(x:ℂ)*phase φ,0,0;0,0,Complex.I*(y:ℂ)]

noncomputable def tripleChainC (x y φ : ℝ) : Matrix (Fin 3) (Fin 2) ℂ :=
  !![Complex.I*(x:ℂ)*phase (-φ),0;0,0;0,Complex.I*(y:ℂ)]

noncomputable def tripleChainOutside (q x y φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -(tripleChainB x y φ*(centerTripleMatrix q)⁻¹*tripleChainC x y φ)

noncomputable def chainDiag (q : ℝ) : ℝ := (1+q^2)/(1+2*q^2)
noncomputable def chainCross (q : ℝ) : ℝ := q^2/(1+2*q^2)

theorem tripleChainOutside_eq (q x y φ : ℝ) :
    tripleChainOutside q x y φ =
      !![((chainDiag q*x^2:ℝ):ℂ),-((chainCross q*x*y:ℝ):ℂ)*phase φ;
          -((chainCross q*x*y:ℝ):ℂ)*phase (-φ),((chainDiag q*y^2:ℝ):ℂ)] := by
  unfold tripleChainOutside
  rw [centerTriple_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tripleChainB,tripleChainC,centerTripleInverse,chainDiag,chainCross,
      Matrix.mul_apply,Matrix.smul_apply,Matrix.neg_apply,Fin.sum_univ_two,Fin.sum_univ_three] <;>
    push_cast <;> ring_nf <;> simp [Complex.I_sq] <;> try ring
  calc
    _=(((x:ℂ)^2*(q:ℂ)^2*(1+(q:ℂ)^2*2)⁻¹)+
        (x:ℂ)^2*(1+(q:ℂ)^2*2)⁻¹)*(phase φ*phase (-φ)) := by ring
    _=_ := by rw [phase_unit,mul_one]

/-- Every strictly positive real symmetric two-port magnitude with
c²<ab admits an exact four-edge Schur realization. The internal path
weights may grow in the positive-semidefinite boundary limit. -/
theorem tripleChain_realize_magnitudes (a b c : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hdet : c^2 < a*b) :
    ∃ q x y : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      chainDiag q*x^2=a ∧ chainDiag q*y^2=b ∧ chainCross q*x*y=c := by
  let R := Real.sqrt a*Real.sqrt b
  have hR : 0 < R := mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb)
  have hR2 : R^2=a*b := by
    unfold R
    rw [mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
  have hcR : c<R := by nlinarith only [hdet,hR2,hc,hR]
  let r := c/R
  have hr0 : 0 ≤ r := div_nonneg hc hR.le
  have hr1 : r<1 := (div_lt_one hR).mpr hcR
  let q := Real.sqrt (r/(1-r))
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q^2=r/(1-r) := Real.sq_sqrt (div_nonneg hr0 (by linarith))
  have hqr : q^2=r*(1+q^2) := by
    rw [hq2]
    field_simp [show 1-r ≠ 0 by linarith] <;> ring
  have hd : 0 < chainDiag q := by unfold chainDiag;positivity
  have hk : chainCross q=r*chainDiag q := by
    unfold chainCross chainDiag
    calc
      _=r*(1+q^2)/(1+2*q^2) := congrArg (fun z : ℝ=>z/(1+2*q^2)) hqr
      _=_ := by ring
  let x := Real.sqrt (a/chainDiag q)
  let y := Real.sqrt (b/chainDiag q)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hx2 : x^2=a/chainDiag q := Real.sq_sqrt (div_nonneg ha.le hd.le)
  have hy2 : y^2=b/chainDiag q := Real.sq_sqrt (div_nonneg hb.le hd.le)
  have hxa : chainDiag q*x^2=a := by rw [hx2];field_simp [hd.ne'] <;> ring
  have hyb : chainDiag q*y^2=b := by rw [hy2];field_simp [hd.ne'] <;> ring
  have hprod2 : (chainDiag q*x*y)^2=R^2 := by
    calc
      _=(chainDiag q*x^2)*(chainDiag q*y^2) := by ring
      _=_ := by rw [hxa,hyb,hR2]
  have hprod : chainDiag q*x*y=R := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hprod2) with H|H
    · exact H
    · have hpos : 0 ≤ chainDiag q*x*y := by positivity
      linarith
  refine ⟨q,x,y,hq,hx,hy,hxa,hyb,?_⟩
  rw [hk]
  calc
    _=r*(chainDiag q*x*y) := by ring
    _=c := by rw [hprod];unfold r;field_simp [hR.ne']

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- The diagonal and off-diagonal modulus of an arbitrary same-colour
PSD load, with its zero-phase four-edge-path coupling negative real. -/
noncomputable def alignedNegativePort (T : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0,-(‖T 0 1‖:ℂ);-(‖T 0 1‖:ℂ),T 1 1]

/-- The actual strictly regularized PSD diagonals and exact modulus
admit a four-edge path at identical weights, independent of phase. -/
theorem arbitrary_negative_same_load_magnitude
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q x y : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      chainDiag q*x^2=(T 0 0).re+ε ∧
      chainDiag q*y^2=(T 1 1).re+ε ∧
      chainCross q*x*y=‖T 0 1‖ := by
  let a := (T 0 0).re+ε
  let b := (T 1 1).re+ε
  let c := ‖T 0 1‖
  have hc : 0 ≤ c := norm_nonneg _
  have h00 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=0))
  have h11 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=1))
  have h0 : 0 ≤ (T 0 0).re := (RCLike.nonneg_iff.mp (hT.diag_nonneg (i:=0))).1
  have h1 : 0 ≤ (T 1 1).re := (RCLike.nonneg_iff.mp (hT.diag_nonneg (i:=1))).1
  have ha : 0 < a := by unfold a;linarith
  have hb : 0 < b := by unfold b;linarith
  have hdet : c^2 ≤ (T 0 0).re*(T 1 1).re := by
    have H := (RCLike.nonneg_iff.mp hT.det_nonneg).1
    change 0 ≤ T.det.re at H
    rw [psd_two_det_re _ hT] at H
    exact sub_nonneg.mp H
  have hstrict : c^2 < a*b := by
    unfold a b
    nlinarith only [hdet,mul_nonneg h0 hε.le,mul_nonneg h1 hε.le,mul_pos hε hε]
  exact tripleChain_realize_magnitudes a b c ha hb hc hstrict

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior
open scoped Matrix ComplexOrder

/-- Every PSD same-colour exterior load, including the rank-one boundary,
is approximable by the actual four-edge path with arbitrarily small
positive diagonal mass surplus. The identical weights at zero phase
realize the negative-real aligned exterior load. -/
theorem arbitrary_negative_same_load_phase_realization
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ q x y φ : ℝ,0 ≤ q ∧ 0 ≤ x ∧ 0 ≤ y ∧
      tripleChainOutside q x y φ=T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) ∧
      tripleChainOutside q x y 0=alignedNegativePort T+(ε:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ) := by
  let a := (T 0 0).re+ε
  let b := (T 1 1).re+ε
  let c := ‖T 0 1‖
  have h00 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=0))
  have h11 := real_of_complex_nonneg _ (hT.diag_nonneg (i:=1))
  obtain ⟨q,x,y,hq,hx,hy,hxa,hyb,hxy⟩ :=
    arbitrary_negative_same_load_magnitude T hT ε hε
  obtain ⟨φ,hφ⟩ := same_phase_exists (T 0 1)
  have hφ' : T 0 1= -(c:ℂ)*phase φ := hφ
  have h10 : T 1 0=star (T 0 1) := (hT.isHermitian.apply 1 0).symm
  have h10' : T 1 0= -(c:ℂ)*phase (-φ) := by
    calc
      _=star (T 0 1) := h10
      _=star (-(c:ℂ)*phase φ) := congrArg star hφ'
      _=_ := by rw [star_mul,star_neg,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring
  have ha : ((T 0 0).re+ε:ℝ) = a := rfl
  have hb : ((T 1 1).re+ε:ℝ) = b := rfl
  have ha' : (a:ℂ)=T 0 0+(ε:ℂ) := by
    change (((T 0 0).re+ε:ℝ):ℂ)=T 0 0+(ε:ℂ)
    rw [Complex.ofReal_add,←h00]
  have hb' : (b:ℂ)=T 1 1+(ε:ℂ) := by
    change (((T 1 1).re+ε:ℝ):ℂ)=T 1 1+(ε:ℂ)
    rw [Complex.ofReal_add,←h11]
  refine ⟨q,x,y,φ,hq,hx,hy,?_,?_⟩
  · rw [tripleChainOutside_eq,hxa,hyb,hxy,ha,hb]
    ext i j
    fin_cases i <;> fin_cases j
    · change (a:ℂ)=T 0 0+(ε:ℂ)*1
      rw [mul_one,ha']
    · change -(c:ℂ)*phase φ=T 0 1+(ε:ℂ)*0
      rw [mul_zero,add_zero,←hφ']
    · change -(c:ℂ)*phase (-φ)=T 1 0+(ε:ℂ)*0
      rw [mul_zero,add_zero,←h10']
    · change (b:ℂ)=T 1 1+(ε:ℂ)*1
      rw [mul_one,hb']
  · rw [tripleChainOutside_eq,hxa,hyb,hxy,ha,hb,neg_zero,phase_zero]
    ext i j
    fin_cases i <;> fin_cases j
    · change (a:ℂ)=T 0 0+(ε:ℂ)*1
      rw [mul_one,ha']
    · change -(c:ℂ)*1= -(c:ℂ)+(ε:ℂ)*0
      ring
    · change -(c:ℂ)*1= -(c:ℂ)+(ε:ℂ)*0
      ring
    · change (b:ℂ)=T 1 1+(ε:ℂ)*1
      rw [mul_one,hb']

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

theorem align_negative_port_similarity (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : T.IsHermitian) :
    ∃ Q : Matrix (Fin 2) (Fin 2) ℂ,
      Qᴴ*Q=1 ∧ Q*Qᴴ=1 ∧ alignedNegativePort T=Q*T*Qᴴ ∧
      (∀ d S,dataOf d (Qᴴ*S*Q)=dataOf d S) ∧
      ∀ S : Matrix (Fin 2) (Fin 2) ℂ,
        (1+S+alignedNegativePort T).det=(1+Qᴴ*S*Q+T).det := by
  obtain ⟨ψ,hz⟩ := same_phase_exists (T 0 1)
  let q := phase ψ
  have hn : ‖q‖=1 := by simp [q,phase,Complex.norm_exp,Complex.mul_re]
  have hq : q*star q=1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hn]
    norm_num
  have hq' : star q*q=1 := by rw [mul_comm,hq]
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1,q]
  have hQ : Qᴴ=Matrix.diagonal ![1,star q] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q,Matrix.conjTranspose_apply,Matrix.diagonal_apply]
  have h₁ : Qᴴ*Q=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq']
    change star q*q=1
    exact hq'
  have h₂ : Q*Qᴴ=1 := by
    rw [hQ]
    unfold Q
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,hq]
    change q*star q=1
    exact hq
  have hT10 : T 1 0=star (T 0 1) := (hT.apply 1 0).symm
  have hTalign : alignedNegativePort T=Q*T*Qᴴ := by
    rw [hQ]
    unfold Q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [alignedNegativePort,Matrix.mul_diagonal,Matrix.diagonal_mul,hq,hq']
    · calc
        _=(-(‖T 0 1‖:ℂ))*(q*star q) := by rw [hq,mul_one]
        _=T 0 1*star q := by rw [←mul_assoc]; exact congrArg (fun z : ℂ=>z*star q) hz.symm
    · have h : q*T 1 0=(-(‖T 0 1‖:ℂ)) := by
        calc
          _=q*star (T 0 1) := by rw [hT10]
          _=q*star ((-(‖T 0 1‖:ℂ))*q) := congrArg (fun z : ℂ=>q*star z) hz
          _=(-(‖T 0 1‖:ℂ))*(q*star q) := by
            rw [star_mul,star_neg]
            have H : star ((‖T 0 1‖:ℝ):ℂ)=(‖T 0 1‖:ℂ) := by simp [Complex.star_def]
            rw [H]
            ring
          _=_ := by rw [hq,mul_one]
      exact h.symm
    · calc
        _=(q*star q)*T 1 1 := by rw [hq,one_mul]
        _=q*T 1 1*star q := by ring
  refine ⟨Q,h₁,h₂,hTalign,?_,?_⟩
  · intro d S
    have Hdiag (i : Fin 2) : (Qᴴ*S*Q) i i=S i i := by
      rw [hQ]
      unfold Q
      fin_cases i <;> simp [Matrix.mul_diagonal,Matrix.diagonal_mul,hq']
      change star q*S 1 1*q=S 1 1
      rw [show star q*S 1 1*q=(star q*q)*S 1 1 by ring,hq',one_mul]
    have Hnorm : ‖(Qᴴ*S*Q) 0 1‖=‖S 0 1‖ := by
      rw [hQ]
      unfold Q
      simp [Matrix.mul_diagonal,Matrix.diagonal_mul,norm_mul,hn]
    unfold dataOf
    rw [Hdiag,Hdiag,Hnorm]
  · intro S
    have heq : Qᴴ*(1+S+alignedNegativePort T)*Q=1+Qᴴ*S*Q+T := by
      rw [hTalign]
      simp only [mul_add,add_mul,mul_one,Matrix.mul_assoc,←Matrix.mul_assoc Qᴴ Q,h₁,Matrix.one_mul,
        ←Matrix.mul_assoc T Qᴴ,Matrix.mul_assoc Q T,Matrix.one_mul]
    calc
      _=(Qᴴ*(1+S+alignedNegativePort T)*Q).det := by
        rw [Matrix.det_mul,Matrix.det_mul,
          show Qᴴ.det*(1+S+alignedNegativePort T).det*Q.det=Qᴴ.det*Q.det*(1+S+alignedNegativePort T).det by ring,
          ←Matrix.det_mul,h₁,Matrix.det_one,one_mul]
      _=_ := by rw [heq]

end Astra2.BenzenoidThreeAdjacent
end



section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

lemma anyPhysicalLoad_zero (c : Fin 2→Bool) : AnyPhysicalLoadValid c 0 := by
  constructor
  · simpa using (Matrix.PosSemidef.zero : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef)
  · intro j k
    simp

lemma anyPhysicalLoad_of_same_psd (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hc : c 0=c 1) (hT : T.PosSemidef) : AnyPhysicalLoadValid c T := by
  constructor
  · rw [hT.isHermitian.eq]
    exact hT.add hT
  · intro j k
    have H : c j=c k := by fin_cases j <;> fin_cases k <;> simp_all
    rw [if_pos H]
    exact hT.isHermitian.apply j k

lemma anyPhysicalLoad_of_cross (c : Fin 2→Bool) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hc : c 0≠c 1) (hT : (∀ j,0≤T j j) ∧ star (T 1 0)= -T 0 1) :
    AnyPhysicalLoadValid c T := by
  have H : TripleLoadValid 3 T := by simpa [TripleLoadValid] using hT
  refine ⟨triple_load_hermitianPart_psd 3 T H,?_⟩
  have h01 : star (T 0 1)= -T 1 0 := by
    have hh := congrArg star hT.2
    have hh' : T 1 0= -star (T 0 1) := by simpa only [star_star,star_neg] using hh
    rw [hh',neg_neg]
  have hdiag (j : Fin 2) : star (T j j)=T j j := by
    rw [real_of_complex_nonneg _ (hT.1 j)]
    simp [Complex.star_def]
  intro j k
  fin_cases j <;> fin_cases k <;> simp_all [hdiag,hT.2,h01,Ne.symm hc]

noncomputable def anyRetainedAlignedOutside (k : Fin 4) (T : Matrix (Fin 2) (Fin 2) ℂ) :=
  if k=3 then alignedNegativePort T else if k=1 then alignedSamePort T else alignedOppositePort T

/-- Two-terminal exterior rotation preserves the physical scalar
data and the correct actual colour signature. Kind 0 is an inactive
outside sector; its retained endpoints can still be opposite colours. -/
theorem anyRetained_load_alignment (c : Fin 2→Bool) (k : Fin 4)
    (hc : (c 0=c 1)↔k=1∨k=3) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (hT : AnyPhysicalLoadValid c T) (d : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : AnyPhysicalLoadValid c S) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid c R ∧
      dataOf d R=dataOf d S ∧ (1+S+anyRetainedAlignedOutside k T).det=(1+R+T).det := by
  by_cases hsame : c 0=c 1
  · have hT' := anyPhysicalLoad_same_psd c T hT hsame
    have hS' := anyPhysicalLoad_same_psd c S hS hsame
    by_cases h3 : k=3
    · obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_negative_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,anyPhysicalLoad_of_same_psd c _ hsame (hS'.conjTranspose_mul_mul_same Q),hdata _ _,?_⟩
      simpa [anyRetainedAlignedOutside,h3] using hdet S
    · have h1 : k=1 := by rcases hc.mp hsame with h|h;exact h;contradiction
      obtain ⟨Q,hq1,hq2,hTQ,hdata,hdet⟩ := align_same_port_similarity T hT'.isHermitian
      refine ⟨Qᴴ*S*Q,anyPhysicalLoad_of_same_psd c _ hsame (hS'.conjTranspose_mul_mul_same Q),hdata _ _,?_⟩
      simpa [anyRetainedAlignedOutside,h3,h1] using hdet S
  · have h3 : k≠3 := fun e=>hsame (hc.mpr (Or.inr e))
    have h1 : k≠1 := fun e=>hsame (hc.mpr (Or.inl e))
    have hT' := anyPhysicalLoad_cross_skew c T hT hsame
    have hS' := anyPhysicalLoad_cross_skew c S hS hsame
    obtain ⟨Q,hq1,hq2,hTQ,hdata,hvalid,hdet⟩ := align_opposite_port_similarity T hT'.2
    exact ⟨Qᴴ*S*Q,anyPhysicalLoad_of_cross c _ hsame (hvalid S hS'),hdata _ _,
      by simpa [anyRetainedAlignedOutside,h3,h1] using hdet S⟩

noncomputable def anyRetainedLoadCore {ι κ η : Type*} [DecidableEq ι] [Fintype η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (S : η→Matrix (Fin 2) (Fin 2) ℂ) :=
  physicalShift H θ f t+∑ i,anyRetainedLift (e i) (S i)

noncomputable def anyRetainedLoadScore {ι κ η : Type*} [Fintype ι] [DecidableEq ι] [Fintype η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (d : η→ℝ) (S : η→Matrix (Fin 2) (Fin 2) ℂ) :=
  (∏ i,d i)*(anyRetainedLoadCore H θ f t e S).det.re

lemma anyRetained_lift_zero {ι κ : Type*} (e : Fin 2⊕κ≃ι) :
    anyRetainedLift e 0=0 := by
  ext j k
  unfold anyRetainedLift
  cases hj : e.symm j <;> cases hk : e.symm k <;> simp [Matrix.submatrix_apply,hj,hk]

lemma anyRetained_lift_update {ι κ η : Type*} [DecidableEq ι] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (f : ι→Vertex) (t : ℝ)
    (e : η→(Fin 2⊕κ≃ι)) (S : η→Matrix (Fin 2) (Fin 2) ℂ) (i : η) (R : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ f t e (Function.update S i R)=
      anyRetainedLoadCore H θ f t e (Function.update S i 0)+anyRetainedLift (e i) R := by
  classical
  have hf (X : Matrix (Fin 2) (Fin 2) ℂ) :
      ∑ j,anyRetainedLift (e j) (Function.update S i X j)=
        (∑ j∈Finset.univ.erase i,anyRetainedLift (e j) (S j))+anyRetainedLift (e i) X := by
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  unfold anyRetainedLoadCore
  rw [hf R,hf 0,anyRetained_lift_zero]
  abel

/-- Replace one genuine physical outside sector without altering any
other sector or the original retained angular graph. -/
theorem anyRetained_replace_one {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (e : η→(Fin 2⊕κ≃ι)) (kind : η→Fin 4)
    (hk : ∀ i,(f (e i (.inl 0))).2.2=(f (e i (.inl 1))).2.2 ↔ kind i=1∨kind i=3)
    (i : η) (d d' : η→ℝ) (S S' : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (S j))
    (hS' : ∀ j,AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (S' j))
    (hd : ∀ j,0≤d j)
    (hmid : ∀ T : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re ≤ d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) :
    ∃ R : Matrix (Fin 2) (Fin 2) ℂ,AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) R ∧
      dataOf (d' i) R=dataOf (d' i) (S' i) ∧
      anyRetainedLoadScore H θ f t e d S≤
        anyRetainedLoadScore H θ f t e (Function.update d i (d' i)) (Function.update S i R) := by
  classical
  let O := anyRetainedLoadCore H θ f t e (Function.update S i 0)
  have hO (j : η) : AnyPhysicalLoadValid (fun k=>(f (e j (.inl k))).2.2) (Function.update S i 0 j) := by
    by_cases h : j=i
    · subst j; simpa using anyPhysicalLoad_zero (fun k=>(f (e i (.inl k))).2.2)
    · simpa [Function.update,h] using hS j
  obtain ⟨hK,hcol⟩ := anyRetainedPhysicalCore_valid H θ hθ f t e (Function.update S i 0) hO
  have hdO : 0<(anyRetainedOutsideD (e i) O).det :=
    anyRetained_outsideD_det_positive (e i) (fun u=>(f u).2.2) O hK hcol
  have hD : IsUnit (anyRetainedOutsideD (e i) O).det := isUnit_iff_ne_zero.mpr (ne_of_gt hdO)
  let T := anyRetainedOutsideLoad (e i) O
  have hT : AnyPhysicalLoadValid (fun k=>(f (e i (.inl k))).2.2) T :=
    anyRetained_outside_load_signature (e i) (fun u=>(f u).2.2) O hK hcol
  obtain ⟨R,hR,hdata,hdet⟩ :=
    anyRetained_load_alignment (fun k=>(f (e i (.inl k))).2.2) (kind i) (hk i) T hT (d' i) (S' i) (hS' i)
  let ds := Function.update d i (d' i)
  let Ss := Function.update S i R
  have hsplit : anyRetainedLoadCore H θ f t e S=O+anyRetainedLift (e i) (S i) := by
    simpa [Function.update_eq_self,O] using anyRetained_lift_update H θ f t e S i (S i)
  have hsplit' : anyRetainedLoadCore H θ f t e Ss=O+anyRetainedLift (e i) R :=
    anyRetained_lift_update H θ f t e S i R
  let z := (anyRetainedOutsideD (e i) O).det
  have hz : 0 ≤ z.re := (RCLike.pos_iff.mp hdO).1.le
  have hzi : z.im=0 := (RCLike.pos_iff.mp hdO).2
  have hf : (anyRetainedLoadCore H θ f t e S).det.re=z.re*(1+S i+T).det.re := by
    rw [hsplit,anyRetained_outside_det_factor (e i) O hD]
    change (z*(1+S i+T).det).re=_
    simp [Complex.mul_re,hzi]
  have hf' : (anyRetainedLoadCore H θ f t e Ss).det.re=z.re*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re := by
    rw [hsplit',anyRetained_outside_det_factor (e i) O hD]
    change (z*(1+R+T).det).re=_
    rw [←hdet]
    simp [Complex.mul_re,hzi]
  have hprod (f : η→ℝ) (v : ℝ) :
      ∏ j,Function.update f i v j=(∏ j∈Finset.univ.erase i,f j)*v := by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      simp [Function.update,(Finset.mem_erase.mp hj).1]
    · simp
  have hpd : (∏ j,d j)=(∏ j∈Finset.univ.erase i,d j)*d i := by
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hpds : (∏ j,ds j)=(∏ j∈Finset.univ.erase i,d j)*d' i := hprod d _
  have hP : 0 ≤ ∏ j∈Finset.univ.erase i,d j := Finset.prod_nonneg (fun _ _=>hd _)
  refine ⟨R,hR,hdata,?_⟩
  change (∏ j,d j)*(anyRetainedLoadCore H θ f t e S).det.re ≤ (∏ j,ds j)*(anyRetainedLoadCore H θ f t e Ss).det.re
  rw [hpd,hpds,hf,hf']
  have H := mul_le_mul_of_nonneg_left (hmid T hT) (mul_nonneg hP hz)
  calc
    _=((∏ j∈Finset.univ.erase i,d j)*z.re)*(d i*(1+S i+T).det.re) := by ring
    _ ≤ ((∏ j∈Finset.univ.erase i,d j)*z.re)*
        (d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) := H
    _=_ := by ring

/-- All actual sector substitutions preserve scalar data of the zero-phase
target, while each intermediate retained phase remains free. -/
theorem anyRetained_replace_all_rotated {ι κ η : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (H : Finset Cell) (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (f : ι→Vertex) (t : ℝ) (ports : η→(Fin 2⊕κ≃ι)) (kind : η→Fin 4)
    (hkind : ∀ i,(f (ports i (.inl 0))).2.2=(f (ports i (.inl 1))).2.2 ↔ kind i=1∨kind i=3)
    (d d' : η→ℝ) (S S' : η→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (S j))
    (hS' : ∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (S' j))
    (hd : ∀ j,0≤d j) (hd' : ∀ j,0≤d' j)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),AnyPhysicalLoadValid (fun k=>(f (ports i (.inl k))).2.2) T→
      d i*(1+S i+T).det.re≤d' i*(1+S' i+anyRetainedAlignedOutside (kind i) T).det.re) :
    ∃ R : η→Matrix (Fin 2) (Fin 2) ℂ,
      (∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (R j)) ∧
      (∀ j,dataOf (d' j) (R j)=dataOf (d' j) (S' j)) ∧
      anyRetainedLoadScore H θ f t ports d S≤anyRetainedLoadScore H θ f t ports d' R := by
  classical
  have hex (J : Finset (η)) :
      ∃ (e : η→ℝ) (R : η → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ j,0 ≤ e j) ∧ (∀ j,AnyPhysicalLoadValid (fun k=>(f (ports j (.inl k))).2.2) (R j)) ∧
        (∀ j∈J,e j=d' j ∧ dataOf (e j) (R j)=dataOf (d' j) (S' j)) ∧
        (∀ j∉J,e j=d j ∧ R j=S j) ∧
        anyRetainedLoadScore H θ f t ports d S ≤ anyRetainedLoadScore H θ f t ports e R := by
    induction J using Finset.induction_on with
    | empty => exact ⟨d,S,hd,hS,by simp,fun _ _=>⟨rfl,rfl⟩,le_rfl⟩
    | @insert k J hk ih =>
      obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := ih
      have hm (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (fun l=>(f (ports k (.inl l))).2.2) T) :
          e k*(1+R k+T).det.re ≤ d' k*(1+S' k+anyRetainedAlignedOutside (kind k) T).det.re := by
        obtain ⟨hed,hRs⟩ := hnot k hk
        rw [hed,hRs]
        exact hmid k T hT
      obtain ⟨A,hA,hdata,hcomp⟩ :=
        anyRetained_replace_one H θ hθ f t ports kind hkind k e d' R S' hR hS' he hm
      let e' := Function.update e k (d' k)
      let R' := Function.update R k A
      refine ⟨e',R',?_,?_,?_,?_,hscore.trans hcomp⟩
      · intro j
        by_cases h : j=k
        · subst j;simpa [e'] using hd' k
        · simpa [e',Function.update,h] using he j
      · intro j
        by_cases h : j=k
        · subst j;simpa [R'] using hA
        · simpa [R',Function.update,h] using hR j
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact ⟨by simp [e'],by simpa [e',R'] using hdata⟩
        · have h : j≠k := fun hh=>hk (hh ▸ hj)
          simpa [e',R',Function.update,h] using hJ j hj
      · intro j hj
        have h : j≠k := fun hh=>hj (Finset.mem_insert.mpr (Or.inl hh))
        have hn : j∉J := fun hmem=>hj (Finset.mem_insert_of_mem hmem)
        simpa [e',R',Function.update,h] using hnot j hn
  obtain ⟨e,R,he,hR,hJ,hnot,hscore⟩ := hex Finset.univ
  have hed : e=d' := funext (fun j=>(hJ j (Finset.mem_univ _)).1)
  have hdata (i : η) : dataOf (e i) (R i)=dataOf (d' i) (S' i) :=
    (hJ i (Finset.mem_univ _)).2
  subst e
  exact ⟨R,hR,hdata,hscore⟩
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix
open scoped Matrix ComplexOrder BigOperators

/-- Each pair of actual sector ports is first; the other four ports
and all four original centers form its eight-vertex complement. -/
def straightPhysicalRetainedOutsideOrder (i : Fin 6) : Fin 8 → Fin 6⊕Fin 4 :=
  ![![.inl 1,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 2,.inl 3,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 2,.inl 4,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 3,.inl 5,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 2,.inl 3,.inr 0,.inr 1,.inr 2,.inr 3],![.inl 0,.inl 1,.inl 2,.inl 4,.inr 0,.inr 1,.inr 2,.inr 3]] i

def straightPhysicalSectorRetainedMap (i : Fin 6) : Fin 2⊕Fin 8 → Fin 6⊕Fin 4 :=
  Sum.elim (fun j=>.inl (straightPhysicalEnds i j)) (straightPhysicalRetainedOutsideOrder i)

lemma straightPhysicalSectorRetainedMap_bijective (i : Fin 6) :
    Function.Bijective (straightPhysicalSectorRetainedMap i) := by
  fin_cases i <;> decide +kernel

noncomputable def straightPhysicalSectorRetainedEquiv (i : Fin 6) : Fin 2⊕Fin 8 ≃ Fin 6⊕Fin 4 :=
  Equiv.ofBijective _ (straightPhysicalSectorRetainedMap_bijective i)

lemma straightPhysicalSectorRetainedEquiv_left (i : Fin 6) (j : Fin 2) :
    straightPhysicalSectorRetainedEquiv i (.inl j)=Sum.inl (straightPhysicalEnds i j) := rfl

lemma straightPhysicalSectorRetainedEquiv_right_ne (i : Fin 6) (k : Fin 8) (j : Fin 2) :
    straightPhysicalSectorRetainedEquiv i (.inr k)≠Sum.inl (straightPhysicalEnds i j) := by
  intro h
  have E := (straightPhysicalSectorRetainedEquiv i).injective
    (h.trans (straightPhysicalSectorRetainedEquiv_left i j).symm)
  cases E

lemma straightPhysicalLiftSector_left_left (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (j k : Fin 2) :
    straightPhysicalLiftSector i T
      (straightPhysicalSectorRetainedEquiv i (.inl j))
      (straightPhysicalSectorRetainedEquiv i (.inl k))=T j k := by
  have hn : straightPhysicalEnds i 1≠straightPhysicalEnds i 0 := by
    intro h
    exact (by decide : (1 : Fin 2)≠0) (straightPhysicalEnds_injective i h)
  rw [straightPhysicalSectorRetainedEquiv_left,straightPhysicalSectorRetainedEquiv_left]
  fin_cases j <;> fin_cases k <;>
    simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,hn,Ne.symm hn]

lemma straightPhysicalLiftSector_right_row (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 8) (v : Fin 6⊕Fin 4) :
    straightPhysicalLiftSector i T (straightPhysicalSectorRetainedEquiv i (.inr k)) v=0 := by
  rcases h : straightPhysicalSectorRetainedEquiv i (.inr k) with u|u
  · have hn0 : u≠straightPhysicalEnds i 0 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : u≠straightPhysicalEnds i 1 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases v with v|v <;> simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,hn0,hn1]
  · rcases v with v|v <;> simp [straightPhysicalLiftSector]

lemma straightPhysicalLiftSector_right_col (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin 8) (u : Fin 6⊕Fin 4) :
    straightPhysicalLiftSector i T u (straightPhysicalSectorRetainedEquiv i (.inr k))=0 := by
  rcases h : straightPhysicalSectorRetainedEquiv i (.inr k) with v|v
  · have hn0 : v≠straightPhysicalEnds i 0 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 0
      (h.trans (congrArg Sum.inl e))
    have hn1 : v≠straightPhysicalEnds i 1 := fun e=>straightPhysicalSectorRetainedEquiv_right_ne i k 1
      (h.trans (congrArg Sum.inl e))
    rcases u with u|u <;> simp [straightPhysicalLiftSector,straightPhysicalTerminalLift,hn0,hn1]
  · rcases u with u|u <;> simp [straightPhysicalLiftSector]

theorem straightPhysicalLiftSector_generic (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLift (straightPhysicalSectorRetainedEquiv i) T=straightPhysicalLiftSector i T := by
  ext u v
  obtain ⟨j,rfl⟩:=(straightPhysicalSectorRetainedEquiv i).surjective u
  obtain ⟨k,rfl⟩:=(straightPhysicalSectorRetainedEquiv i).surjective v
  rcases j with j|j <;> rcases k with k|k <;>
    simp [anyRetainedLift,Matrix.submatrix_apply,straightPhysicalLiftSector_left_left,
      straightPhysicalLiftSector_right_row,straightPhysicalLiftSector_right_col]

theorem straightPhysicalSectorRetained_colour (a b : ℤ) (i : Fin 6) :
    (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl 0))).2.2=
    (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl 1))).2.2 ↔
      straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 := by
  rw [straightPhysicalSectorRetainedEquiv_left,straightPhysicalSectorRetainedEquiv_left]
  fin_cases i <;> simp [straightPhysicalVertex,straightPhysicalPort,straightPhysicalEnds,straightPhysicalSectorKind]

lemma straightPhysicalLoadRetained_generic (H : Finset Cell) (a b : ℤ)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) :
    anyRetainedLoadCore H θ (straightPhysicalVertex a b) t straightPhysicalSectorRetainedEquiv S=
      straightPhysicalLoadRetained H a b θ t S := by
  simp [anyRetainedLoadCore,straightPhysicalLoadRetained,straightPhysicalLiftSector_generic]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- Precisely the normalized physical scalar cone for the corrected bent
four-center path. T is unbounded, all other diagonal/mass/gap loads
are in [0,1], distinct endpoint moduli have the half bound, and the
five actual two-port contractions lower-bound both diagonal loads. -/
structure BentCorrectedScalarData where
  v : Fin 18 → ℝ
  nonneg : ∀ i,0≤v i
  unitBound : ∀ i, i≠0 → v i≤1
  hs4 : v 12≤1/2
  hs5 : v 15≤1/2
  h0a : (v 3)^2≤v 1
  h0b : (v 3)^2≤v 2
  h1a : (v 6)^2≤v 4
  h1b : (v 6)^2≤v 5
  h2a : (v 9)^2≤v 7
  h2b : (v 9)^2≤v 8
  h4a : (v 12)^2≤v 10
  h4b : (v 12)^2≤v 11
  h5a : (v 15)^2≤v 13
  h5b : (v 15)^2≤v 14

noncomputable def bentCorrectedProd (v : Fin 18 → ℝ) : List (Fin 18) → ℝ
  | [] => 1
  | i::l => v i*bentCorrectedProd v l

lemma bentCorrectedProd_nonneg (d : BentCorrectedScalarData) (l : List (Fin 18)) : 0≤bentCorrectedProd d.v l := by
  induction l with
  | nil => simp [bentCorrectedProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def bentCorrectedCap (d : BentCorrectedScalarData) (i : Fin 18) : ℝ :=
  if i=12 ∨ i=15 then 1/2 else if i=0 then d.v i else 1

lemma bentCorrectedCap_bound (d : BentCorrectedScalarData) (i : Fin 18) : d.v i≤bentCorrectedCap d i := by
  by_cases h : i=12 ∨ i=15
  · rw [bentCorrectedCap,if_pos h]
    rcases h with rfl|rfl
    · exact d.hs4
    · exact d.hs5
  · rw [bentCorrectedCap,if_neg h]
    split
    · exact le_rfl
    · exact d.unitBound i ‹i≠0›

lemma bentCorrectedCap_nonneg (d : BentCorrectedScalarData) (i : Fin 18) : 0≤bentCorrectedCap d i :=
  (d.nonneg i).trans (bentCorrectedCap_bound d i)

lemma bentCorrectedProd_cap (d : BentCorrectedScalarData) (l : List (Fin 18)) :
    bentCorrectedProd d.v l≤bentCorrectedProd (bentCorrectedCap d) l := by
  induction l with
  | nil => simp [bentCorrectedProd]
  | cons i l ih =>
    exact mul_le_mul (bentCorrectedCap_bound d i) ih (bentCorrectedProd_nonneg d l) (bentCorrectedCap_nonneg d i)

lemma bentCorrectedProduct_drop (d : BentCorrectedScalarData) (l q e : List (Fin 18)) (c : ℝ)
    (h : bentCorrectedProd d.v l=bentCorrectedProd d.v q*bentCorrectedProd d.v e)
    (hc : bentCorrectedProd (bentCorrectedCap d) e≤c) :
    bentCorrectedProd d.v l≤c*bentCorrectedProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((bentCorrectedProd_cap d e).trans hc) (bentCorrectedProd_nonneg d q)

/-- Replacing one actual diagonal with the square of its physical
cross modulus preserves a lower bound on the donor monomial. -/
lemma bentCorrectedProduct_lower_replace (d : BentCorrectedScalarData) (l k c : List (Fin 18))
    (a m : Fin 18) (h : (d.v m)^2≤d.v a)
    (hl : bentCorrectedProd d.v l=d.v a*bentCorrectedProd d.v c)
    (hk : bentCorrectedProd d.v k=(d.v m)^2*bentCorrectedProd d.v c) :
    bentCorrectedProd d.v k≤bentCorrectedProd d.v l := by
  rw [hl,hk]
  exact mul_le_mul_of_nonneg_right h (bentCorrectedProd_nonneg d c)

/-- Exact weighted AM-GM scalar capacity used by the corrected bent-path
angular certificate; the two donors carry the same physical angle.
It permits different T degrees and the true cross-contraction factors. -/
theorem bentCorrectedAMGM_capacity (n p q r w : ℝ) (hn : 0≤n) (hp : 0≤p) (hq : 0≤q)
    (hr : 0≤r) (hw : 0<w) (h : n^2≤r*p*q) :
    n≤(w/2)*p+(r/(2*w))*q := by
  let A := (w/2)*p
  let B := (r/(2*w))*q
  have hA : 0≤A := by unfold A;positivity
  have hB : 0≤B := by unfold B;positivity
  have hAB : 4*A*B=r*p*q := by
    unfold A B
    field_simp [hw.ne'] <;> ring
  have hsq : n^2≤(A+B)^2 := by
    nlinarith only [h,hAB,sq_nonneg (A-B)]
  by_contra hn'
  have hlt : A+B<n := lt_of_not_ge hn'
  have hpos := mul_pos (sub_pos.mpr hlt) (show 0<n+(A+B) by linarith)
  nlinarith only [hsq,hpos]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-- All genuinely physically realized exterior entries are at most
the coupling scale X=t², and each two-port modulus squared is bounded
by X times the corresponding diagonal. -/
def PathPortBounds (X : ℝ) (s : SectorData) : Prop :=
  0≤ s.α ∧ s.α≤X ∧ 0≤ s.β ∧ s.β≤X ∧ 0≤ s.b ∧ s.b≤X ∧
    s.b^2≤X*s.α ∧ s.b^2≤X*s.β

lemma pathPortBounds_of_same (X : ℝ) (s : SectorData) (h : s.Valid X)
    (hX : 0≤X) (ha : s.α≤X) (hb : s.β≤X) : PathPortBounds X s := by
  refine ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,?_,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  linarith only [h.2.2.2.2.1,hX]

lemma pathPortBounds_of_cross (X : ℝ) (s : SectorData) (h : CrossValid X s)
    (ha : s.α≤X) (hb : s.β≤X) (he : s.b≤X) : PathPortBounds X s :=
  ⟨h.2.1,ha,h.2.2.1,hb,h.2.2.2.1,he,h.2.2.2.2.1,h.2.2.2.2.2⟩

lemma pathPortBounds_of_coincident (X : ℝ) (s : SectorData)
    (ha : s.α=s.b) (hb : s.β=s.b) (hn : 0≤ s.b) (he : s.b≤X) : PathPortBounds X s := by
  have H := mul_le_mul_of_nonneg_right he hn
  refine ⟨by simpa [ha] using hn,by simpa [ha] using he,
    by simpa [hb] using hn,by simpa [hb] using he,hn,he,?_,?_⟩
  · rw [ha];nlinarith only [H]
  · rw [hb];nlinarith only [H]

lemma path_normalize_square_le (X a b : ℝ) (hX : 0<X) (h : b^2≤X*a) :
    (b/X)^2≤a/X := by
  calc
    _=b^2/X^2 := by rw [div_pow]
    _≤(X*a)/X^2 := div_le_div_of_nonneg_right h (sq_nonneg _)
    _=a/X := by field_simp [hX.ne'] <;> ring

lemma path_normalize_gap_nonneg (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : s.b^2≤ s.α*s.β) : 0≤(s.α/X)*(s.β/X)-(s.b/X)^2 := by
  rw [div_mul_div_comm,div_pow,pow_two X]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right h (mul_nonneg hX.le hX.le))

lemma path_normalize_gap_le_one (X : ℝ) (s : SectorData) (hX : 0<X)
    (h : PathPortBounds X s) : (s.α/X)*(s.β/X)-(s.b/X)^2≤1 := by
  have ha0 := div_nonneg h.1 hX.le
  have ha1 : s.α/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.1)
  have hb0 := div_nonneg h.2.2.1 hX.le
  have hb1 : s.β/X≤1 := (div_le_iff₀ hX).mpr (by simpa using h.2.2.2.1)
  have H := mul_le_mul ha1 hb1 hb0 zero_le_one
  nlinarith only [H,sq_nonneg (s.b/X)]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior

/-- Exact normalization of the real original physical sector data.
The PSD gaps belong only to the actual same-colour distinct endpoint
sectors; opposite-colour sectors need no false PSD assumption. -/
noncomputable def straightOfPhysicalSectors (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 0).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 0).b^2≤(s 0).α*(s 0).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) : StraightScalarData := by
  let X := t^2
  have hX : 0<X := sq_pos_of_pos ht
  let A (i : Fin 6) := (s i).α/X
  let B (i : Fin 6) := (s i).β/X
  let C (i : Fin 6) := (s i).b/X
  let G (i : Fin 6) := A i*B i-(C i)^2
  have hA0 (i : Fin 6) : 0≤A i := div_nonneg (h i).1 hX.le
  have hB0 (i : Fin 6) : 0≤B i := div_nonneg (h i).2.2.1 hX.le
  have hC0 (i : Fin 6) : 0≤C i := div_nonneg (h i).2.2.2.2.1 hX.le
  have hA1 (i : Fin 6) : A i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.1)
  have hB1 (i : Fin 6) : B i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.1)
  have hC1 (i : Fin 6) : C i≤1 := (div_le_iff₀ hX).mpr (by simpa using (h i).2.2.2.2.2.1)
  have hA_sq (i : Fin 6) : (C i)^2≤A i := path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.1
  have hB_sq (i : Fin 6) : (C i)^2≤B i := path_normalize_square_le X _ _ hX (h i).2.2.2.2.2.2.2
  have hC_half0 : C 0≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf0]
  have hC_half5 : C 5≤1/2 := by
    apply (div_le_iff₀ hX).mpr
    linarith only [hhalf1]
  have hG00 : 0≤G 0 := path_normalize_gap_nonneg X _ hX hpsd0
  have hG01 : 0≤G 5 := path_normalize_gap_nonneg X _ hX hpsd1
  have hG1 (i : Fin 6) : G i≤1 := path_normalize_gap_le_one X _ hX (h i)
  refine ⟨![t,A 0,B 0,C 0,C 1,A 2,B 2,C 2,A 3,B 3,C 3,C 4,A 5,B 5,C 5,G 0,G 5],?_,?_,hC_half0, hC_half5, hA_sq 0, hB_sq 0, hA_sq 2, hB_sq 2, hA_sq 3, hB_sq 3, hA_sq 5, hB_sq 5⟩
  · intro i
    fin_cases i
    · exact ht.le
    · exact hA0 0
    · exact hB0 0
    · exact hC0 0
    · exact hC0 1
    · exact hA0 2
    · exact hB0 2
    · exact hC0 2
    · exact hA0 3
    · exact hB0 3
    · exact hC0 3
    · exact hC0 4
    · exact hA0 5
    · exact hB0 5
    · exact hC0 5
    · exact hG00
    · exact hG01
  · intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hA1 0
    · exact hB1 0
    · exact hC1 0
    · exact hC1 1
    · exact hA1 2
    · exact hB1 2
    · exact hC1 2
    · exact hA1 3
    · exact hB1 3
    · exact hC1 3
    · exact hC1 4
    · exact hA1 5
    · exact hB1 5
    · exact hC1 5
    · exact hG1 0
    · exact hG1 5

theorem straightOfPhysicalSectors_psd (t : ℝ) (ht : 0<t)
    (s : Fin 6→SectorData) (h : ∀ i,PathPortBounds (t^2) (s i))
    (hhalf0 : 2*(s 0).b≤t^2) (hhalf1 : 2*(s 5).b≤t^2)
    (hpsd0 : (s 0).b^2≤(s 0).α*(s 0).β)
    (hpsd1 : (s 5).b^2≤(s 5).α*(s 5).β) :
    let d := straightOfPhysicalSectors t ht s h hhalf0 hhalf1 hpsd0 hpsd1
    d.v 1*d.v 2=d.v 15+(d.v 3)^2 ∧
      d.v 12*d.v 13=d.v 16+(d.v 14)^2 := by
  dsimp [straightOfPhysicalSectors]
  constructor <;> ring

end Astra2.BenzenoidFourAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Unlike both endpoint sector outer paths, the actual middle root
has positive real zero-phase Schur sign. -/
def PositiveSameShape (S : Matrix (Fin 2) (Fin 2) ℂ) (d : SectorData) (φ : ℝ) : Prop :=
  S 0 0=(d.α:ℂ) ∧ S 1 1=(d.β:ℂ) ∧
  S 0 1=(d.b:ℂ)*phase φ ∧ S 1 0=(d.b:ℂ)*phase (-φ)

lemma positive_phase_exists (z : ℂ) : ∃ φ : ℝ,z=(‖z‖:ℂ)*phase φ := by
  obtain ⟨φ,hφ⟩ := same_phase_exists (-z)
  rw [norm_neg] at hφ
  exact ⟨φ,by linear_combination -hφ⟩

lemma positive_same_shape_exists (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ) (hS : S.PosSemidef) :
    ∃ φ,PositiveSameShape S (dataOf D S) φ := by
  obtain ⟨φ,hφ⟩ := positive_phase_exists (S 0 1)
  refine ⟨φ,real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),hφ,?_⟩
  change S 1 0=(‖S 0 1‖:ℂ)*phase (-φ)
  calc
    _=star (S 0 1) := (hS.isHermitian.apply 1 0).symm
    _=star ((‖S 0 1‖:ℂ)*phase φ) := congrArg star hφ
    _=_ := by rw [star_mul,phase_star];simp only [Complex.star_def,Complex.conj_ofReal];ring

lemma positive_same_shape_zero (D : ℝ) (S : Matrix (Fin 2) (Fin 2) ℂ)
    (hS : S.PosSemidef) (hzero : 0 ≤ S 0 1) :
    PositiveSameShape S (dataOf D S) 0 := by
  have H := real_of_complex_nonneg _ hzero
  rw [←complex_norm_eq_re_of_nonneg _ hzero] at H
  refine ⟨real_of_complex_nonneg _ (hS.diag_nonneg (i:=0)),
    real_of_complex_nonneg _ (hS.diag_nonneg (i:=1)),?_,?_⟩
  · simpa [dataOf,phase_zero] using H
  · rw [←hS.isHermitian.apply 1 0,H]
    simp [dataOf,phase_zero,Complex.star_def]

end Astra2.BenzenoidThreeAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
open scoped Matrix ComplexOrder BigOperators

/-- All six exact original physical sector shapes, not a surrogate
common-colour graph. In particular kind zero has no Schur load. -/
def straightPhysicalSectorShapes (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (q : Fin 6→SectorData) (φ : Fin 6→ℝ) : Prop :=
  ∀ i,if straightPhysicalSectorKind i=1 then SameShape (S i) (q i) (φ i)
    else if straightPhysicalSectorKind i=2 then CrossShape (S i) (q i) (φ i)
    else if straightPhysicalSectorKind i=3 then PositiveSameShape (S i) (q i) (φ i)
    else S i=0

theorem straightPhysicalSectorScalarModel_eq (t : ℝ) (ht : 0<t)
    (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 0).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 0).b^2≤(q 0).α*(q 0).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : straightPhysicalSectorShapes S q φ) :
    S=straightPhysicalScalarSector
      (straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ := by
  have hm (x : ℝ) : t^2*(x/t^2)=x := by field_simp [ht.ne'] <;> ring
  funext i
  fin_cases i
  · have H : SameShape (S 0) (q 0) (φ 0) := by
      simpa [straightPhysicalSectorKind] using hs 0
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : PositiveSameShape (S 1) (q 1) (φ 1) := by
      simpa [straightPhysicalSectorKind] using hs 1
    obtain ⟨h0,h1,h01,h10⟩:=H
    obtain ⟨ha,hb'⟩:=hcoin 1 (by decide)
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10,ha,hb']
  · have H : CrossShape (S 2) (q 2) (φ 2) := by
      simpa [straightPhysicalSectorKind] using hs 2
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : CrossShape (S 3) (q 3) (φ 3) := by
      simpa [straightPhysicalSectorKind] using hs 3
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]
  · have H : PositiveSameShape (S 4) (q 4) (φ 4) := by
      simpa [straightPhysicalSectorKind] using hs 4
    obtain ⟨h0,h1,h01,h10⟩:=H
    obtain ⟨ha,hb'⟩:=hcoin 4 (by decide)
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10,ha,hb']
  · have H : SameShape (S 5) (q 5) (φ 5) := by
      simpa [straightPhysicalSectorKind] using hs 5
    obtain ⟨h0,h1,h01,h10⟩:=H
    ext j k
    fin_cases j <;> fin_cases k <;>
      simp [straightPhysicalScalarSector,straightOfPhysicalSectors,hm,h0,h1,h01,h10]

/-- After replacing all exterior sectors, retaining actual phase
dependence at the original ten vertices, the determinant is the
corresponding exact ungauged physical scalar determinant. -/
theorem straightPhysicalSectorScalarDet_eq {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t) (q : Fin 6→SectorData) (hb : ∀ i,PathPortBounds (t^2) (q i))
    (hhalf0 : 2*(q 0).b≤t^2) (hhalf1 : 2*(q 5).b≤t^2)
    (hpsd0 : (q 0).b^2≤(q 0).α*(q 0).β)
    (hpsd1 : (q 5).b^2≤(q 5).α*(q 5).β)
    (S : Fin 6→Matrix (Fin 2) (Fin 2) ℂ) (φ : Fin 6→ℝ)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 → (q i).α=(q i).b ∧ (q i).β=(q i).b)
    (hs : straightPhysicalSectorShapes S q φ) :
    (straightPhysicalLoadRetained H a b θ t S).det =
      (straightPhysicalUngaugedMatrix (straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1).v φ).det := by
  rw [straightPhysicalSectorScalarModel_eq t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S φ hcoin hs]
  let d := straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  change (straightPhysicalLoadRetained H a b θ (d.v 0) (straightPhysicalScalarSector d.v φ)).det=
    (straightPhysicalUngaugedMatrix d.v φ).det
  calc
    _=(((straightPhysicalLoadRetained H a b θ (d.v 0) (straightPhysicalScalarSector d.v φ)).submatrix
      straightPhysicalRetainedEquiv straightPhysicalRetainedEquiv)).det :=
      (Matrix.det_submatrix_equiv_self straightPhysicalRetainedEquiv _).symm
    _=_ := by rw [straightPhysicalLoadRetained_scalar_eq hC θ hθ hgC hgP d.v φ]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Zero diagonal and off-diagonal scalar data force the actual mixed
colour Schur load to be zero, including the reversed coupling. -/
theorem anyPhysicalLoad_zero_of_data (c : Fin 2→Bool)
    (R : Matrix (Fin 2) (Fin 2) ℂ) (D : ℝ) (hR : AnyPhysicalLoadValid c R)
    (hdata : dataOf D R=dataOf D 0) : R=0 := by
  have ha : (R 0 0).re=0 := by
    simpa [dataOf] using congrArg SectorData.α hdata
  have hb : (R 1 1).re=0 := by
    simpa [dataOf] using congrArg SectorData.β hdata
  have hc : ‖R 0 1‖=0 := by
    simpa [dataOf] using congrArg SectorData.b hdata
  have hdiag := anyPhysicalLoad_diagonal_nonneg c R hR
  have h00 : R 0 0=0 := by rw [real_of_complex_nonneg _ (hdiag 0),ha];simp
  have h11 : R 1 1=0 := by rw [real_of_complex_nonneg _ (hdiag 1),hb];simp
  have h01 : R 0 1=0 := norm_eq_zero.mp hc
  have h10 : R 1 0=0 := by
    have H := hR.2 0 1
    rw [h01] at H
    have H' : star (R 1 0)=0 := by simpa using H
    have H'' := congrArg star H'
    simpa using H''
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h00,h11,h01,h10]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Matrix Astra2.BenzenoidFourAdjacent Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent
open scoped Matrix ComplexOrder BigOperators

theorem straightPhysical_compare_all_loaded_conditional
    (hAlign : straightPhysicalScalarAlignClaim)
    {H : Finset Cell} {a b : ℤ} (hC : closedFullCluster H (straightPhysicalCluster a b))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hgC : ∀ i j : Fin 4,lace (straightPhysicalCenter a b i) (straightPhysicalCenter a b j) →
      θ (straightPhysicalCenter a b i) (straightPhysicalCenter a b j)=0)
    (hgP : ∀ k,θ (straightPhysicalCenter a b (straightPhysicalPortCenter k)) (straightPhysicalPort a b k)=0)
    (t : ℝ) (ht : 0<t)
    (d d' : Fin 6→ℝ) (S S' : Fin 6→Matrix (Fin 2) (Fin 2) ℂ)
    (hS : ∀ i,AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S i))
    (hS' : ∀ i,AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) (S' i))
    (hd : ∀ i,0≤d i) (hd' : ∀ i,0≤d' i)
    (hb : ∀ i,PathPortBounds (t^2) (dataOf (d' i) (S' i)))
    (hhalf0 : 2*(dataOf (d' 0) (S' 0)).b≤t^2)
    (hhalf1 : 2*(dataOf (d' 5) (S' 5)).b≤t^2)
    (hpsd0 : (dataOf (d' 0) (S' 0)).b^2≤
      (dataOf (d' 0) (S' 0)).α*(dataOf (d' 0) (S' 0)).β)
    (hpsd1 : (dataOf (d' 5) (S' 5)).b^2≤
      (dataOf (d' 5) (S' 5)).α*(dataOf (d' 5) (S' 5)).β)
    (hcoin : ∀ i,straightPhysicalSectorKind i=3 →
      (dataOf (d' i) (S' i)).α=(dataOf (d' i) (S' i)).b ∧
      (dataOf (d' i) (S' i)).β=(dataOf (d' i) (S' i)).b)
    (hzero : straightPhysicalSectorShapes S' (fun i=>dataOf (d' i) (S' i)) 0)
    (hmid : ∀ i (T : Matrix (Fin 2) (Fin 2) ℂ),
      AnyPhysicalLoadValid (fun k=>(straightPhysicalVertex a b
        (straightPhysicalSectorRetainedEquiv i (.inl k))).2.2) T →
      d i*(1+S i+T).det.re≤
        d' i*(1+S' i+anyRetainedAlignedOutside (straightPhysicalSectorKind i) T).det.re) :
    (∏ i,d i)*(straightPhysicalLoadRetained H a b θ t S).det.re≤
      (∏ i,d' i)*(straightPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
  classical
  obtain ⟨R,hR,hdata,hscore⟩ := anyRetained_replace_all_rotated H θ hθ (straightPhysicalVertex a b) t
    straightPhysicalSectorRetainedEquiv straightPhysicalSectorKind
    (straightPhysicalSectorRetained_colour a b) d d' S S' hS hS' hd hd' hmid
  let q (i : Fin 6) := dataOf (d' i) (S' i)
  let c (i : Fin 6) (j : Fin 2) := (straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hex (i : Fin 6) : ∃ φ : ℝ,
      if straightPhysicalSectorKind i=1 then SameShape (R i) (q i) φ
      else if straightPhysicalSectorKind i=2 then CrossShape (R i) (q i) φ
      else if straightPhysicalSectorKind i=3 then PositiveSameShape (R i) (q i) φ
      else R i=0 := by
    by_cases h1 : straightPhysicalSectorKind i=1
    · have he : c i 0=c i 1 := (straightPhysicalSectorRetained_colour a b i).mpr (Or.inl h1)
      obtain ⟨φ,hφ⟩ := same_shape_exists (d' i) (R i) (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
      rw [hdata i] at hφ
      exact ⟨φ,by simpa [h1,q] using hφ⟩
    · by_cases h2 : straightPhysicalSectorKind i=2
      · have he : c i 0≠c i 1 := by
          intro H
          have E := (straightPhysicalSectorRetained_colour a b i).mp H
          rcases E with h|h <;> rw [h2] at h <;> contradiction
        obtain ⟨hd,hsk⟩ := anyPhysicalLoad_cross_skew (c i) _ (hR i) he
        obtain ⟨φ,hφ⟩ := cross_shape_exists (d' i) (R i) hd hsk
        rw [hdata i] at hφ
        exact ⟨φ,by simpa [h1,h2,q] using hφ⟩
      · by_cases h3 : straightPhysicalSectorKind i=3
        · have he : c i 0=c i 1 := (straightPhysicalSectorRetained_colour a b i).mpr (Or.inr h3)
          obtain ⟨φ,hφ⟩ := positive_same_shape_exists (d' i) (R i)
            (anyPhysicalLoad_same_psd (c i) _ (hR i) he)
          rw [hdata i] at hφ
          exact ⟨φ,by simpa [h1,h2,h3,q] using hφ⟩
        · have hSz : S' i=0 := by simpa [straightPhysicalSectorShapes,h1,h2,h3] using hzero i
          have hrz : R i=0 := anyPhysicalLoad_zero_of_data (c i) _ (d' i) (hR i) (by rw [hdata i,hSz])
          exact ⟨0,by simp [h1,h2,h3,hrz]⟩
  choose φ hφ using hex
  let ψ := φ
  have hψ : straightPhysicalSectorShapes R q ψ := hφ
  let D := straightOfPhysicalSectors t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  obtain ⟨ha,hb'⟩ := straightOfPhysicalSectors_psd t ht q hb hhalf0 hhalf1 hpsd0 hpsd1
  have he := straightPhysicalSectorScalarDet_eq hC θ hθ hgC hgP t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 R ψ hcoin hψ
  have he' := straightPhysicalSectorScalarDet_eq hC (fun _ _=>0) (by simp) (by simp) (by simp)
    t ht q hb hhalf0 hhalf1 hpsd0 hpsd1 S' 0 hcoin hzero
  have hal : (straightPhysicalLoadRetained H a b θ t R).det.re≤
      (straightPhysicalLoadRetained H a b (fun _ _=>0) t S').det.re := by
    rw [he,he']
    exact hAlign D ψ ha hb'
  unfold anyRetainedLoadScore at hscore
  rw [straightPhysicalLoadRetained_generic,straightPhysicalLoadRetained_generic] at hscore
  exact hscore.trans (mul_le_mul_of_nonneg_left hal (Finset.prod_nonneg (fun i _=>hd' i)))

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped SimpleGraph BigOperators

/-- All ten selected physical vertices are safe for actual external
weighted loading inside any of the six genuine smaller sectors. -/
theorem straightPhysical_sector_protected_safe {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (k : Fin 6 ⊕ Fin 4) :
    awayFromCores (p.part i) (straightPhysicalVertex a b k) := by
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hnot (v : Vertex) (hv : v∈straightPhysicalCluster a b) : ¬cellsOf v⊆p.part i := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
    exact straightPhysical_sector_selected_center_not_full p i j
  have H := closed_cluster_stars_away H (p.part i) (straightPhysicalCluster a b) hC hsub hnot
  have center_safe (j : Fin 4) :
      awayFromCores (p.part i) (straightPhysicalCenter a b j) ∧
        ∀ l,awayFromCores (p.part i) (terminal (straightPhysicalCenter a b j).1
          (straightPhysicalCenter a b j).2.1 (straightPhysicalCenter a b j).2.2 l) := by
    have hj : straightPhysicalCenter a b j∈straightPhysicalCluster a b :=
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    generalize he : straightPhysicalCenter a b j=v at hj ⊢
    obtain ⟨x,y,s⟩ := v
    exact H x y s hj
  rcases k with k|k
  · obtain ⟨j,hj⟩ := straightPhysicalPort_is_center_terminal a b k
    change awayFromCores (p.part i) (straightPhysicalPort a b k)
    rw [hj]
    exact (center_safe _).2 j
  · exact (center_safe k).1

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Keep the selected two boundary ports and all the selected centers
present in this actual root cell; the remaining vertices are exactly
the sector's real internal block. -/
def selectedStraightPhysicalRetainedVertex (a b : ℤ) (i : Fin 6) :
    Fin 2⊕SelectedStraightPhysicalSectorCenter i → Vertex :=
  Sum.elim (fun j=>straightPhysicalPort a b (straightPhysicalEnds i j)) (fun k=>straightPhysicalCenter a b k.val)

def selectedStraightPhysicalBlockVertex {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i) → Vertex :=
  Sum.elim Subtype.val (selectedStraightPhysicalRetainedVertex a b i)

noncomputable def selectedStraightPhysicalBlockEquiv {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) :
    (rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i)) ≃ verts (p.part i) :=
  (Equiv.sumAssoc (rootAny_straightPhysicalInterior p i) (Fin 2) (SelectedStraightPhysicalSectorCenter i)).symm.trans
    (selectedStraightPhysicalWholeSectorEquiv p i)

lemma selectedStraightPhysicalBlockEquiv_val {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i)) :
    (selectedStraightPhysicalBlockEquiv p i u).val=selectedStraightPhysicalBlockVertex p i u := by
  rw [selectedStraightPhysicalBlockEquiv,Equiv.trans_apply,selectedStraightPhysicalWholeSectorEquiv,Equiv.ofBijective_apply]
  change selectedStraightPhysicalWholeSectorVertex p i ((Equiv.sumAssoc _ _ _).symm u)=_
  rcases u with u|(u|u)
  · simp only [Equiv.sumAssoc_symm_apply_inl,selectedStraightPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_straightPhysicalLocalEmbedding_inl,selectedStraightPhysicalBlockVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inl,selectedStraightPhysicalWholeSectorVertex,Sum.elim_inl,
      rootAny_straightPhysicalLocalEmbedding_inr,selectedStraightPhysicalBlockVertex,Sum.elim_inr,selectedStraightPhysicalRetainedVertex]
  · simp only [Equiv.sumAssoc_symm_apply_inr_inr,selectedStraightPhysicalWholeSectorVertex,
      Sum.elim_inr,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex]

noncomputable def selectedStraightPhysicalRetainedB {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (rootAny_straightPhysicalInterior p i) (Fin 2⊕SelectedStraightPhysicalSectorCenter i) ℂ :=
  fun u=>Sum.elim (rootAny_straightPhysicalB p i θ t u) (fun _=>0)

noncomputable def selectedStraightPhysicalRetainedC {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ) :
    Matrix (Fin 2⊕SelectedStraightPhysicalSectorCenter i) (rootAny_straightPhysicalInterior p i) ℂ :=
  Sum.elim (rootAny_straightPhysicalC p i θ t) (fun _ _=>0)

lemma selectedStraightPhysicalRetained_mem_global (a b : ℤ) (i : Fin 6)
    (j : Fin 2⊕SelectedStraightPhysicalSectorCenter i) :
    selectedStraightPhysicalRetainedVertex a b i j∈straightPhysicalGlobalSet a b := by
  rcases j with j|j
  · exact Finset.mem_image.mpr ⟨.inl (straightPhysicalEnds i j),Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨.inr j.val,Finset.mem_univ _,rfl⟩

lemma selectedStraightPhysicalInterior_not_global {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (u : rootAny_straightPhysicalInterior p i) : u.val∉straightPhysicalGlobalSet a b := by
  intro h
  obtain ⟨k,_,he⟩ := Finset.mem_image.mp h
  exact ((rootAny_straightPhysicalInterior_iff p i _).mp u.property).2 k he.symm

/-- The selected finite star modification leaves the actual loaded
sector internal block and its two genuine physical port couplings
unaltered. Every other retained-center coupling to the internal
vertices is zero by original lattice incidence. -/
theorem selectedStraightPhysicalWholeSector_fromBlocks {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (r r' : Vertex→ℝ) (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j)) (t : ℝ) :
    let U := straightPhysicalGlobalSet a b
    loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (selectedStraightPhysicalBlockVertex p i) t =
    Matrix.fromBlocks (rootAny_loadedStraightPhysicalD p i θ W r t)
      (selectedStraightPhysicalRetainedB p i θ t) (selectedStraightPhysicalRetainedC p i θ t)
      (loadedShift (p.part i) φ W' r' (selectedStraightPhysicalRetainedVertex a b i) t) := by
  classical
  dsimp only
  have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  ext u v
  rcases u with u|u <;> rcases v with v|v
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inl u) (.inl v) (Or.inl (selectedStraightPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₁,rootAny_loadedStraightPhysicalD,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,h]
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inl u) (.inr v) (Or.inl (selectedStraightPhysicalInterior_not_global p i u)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₁₂]
    rcases v with v|v
    · rw [show selectedStraightPhysicalRetainedB p i θ t u (.inl v)=rootAny_straightPhysicalB p i θ t u v from rfl,
        rootAny_straightPhysical_B_entry]
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        ((hport (straightPhysicalEnds i v)).2 u.val).2,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) u.val (straightPhysicalCenter a b v.val) :=
        fun h=>(rootAny_straightPhysical_internal_center_noedge p i u v.val) (physical_edge_symm ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩))
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        selectedStraightPhysicalRetainedB,hno]
  · rw [loadedShift_safe_replace_outside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inr u) (.inl v) (Or.inr (selectedStraightPhysicalInterior_not_global p i v)) θ φ W W' r r' t]
    rw [loadedShift_as_weighted,Matrix.fromBlocks_apply₂₁]
    rcases u with u|u
    · rw [show selectedStraightPhysicalRetainedC p i θ t (.inl u) v=rootAny_straightPhysicalC p i θ t u v from rfl,
        rootAny_straightPhysical_C_entry _ _ _ hθ]
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        ((hport (straightPhysicalEnds i u)).2 v.val).1,Matrix.mul_apply] <;> ring
    · have hno : ¬IsEdge (p.part i) (straightPhysicalCenter a b u.val) v.val :=
        fun h=>(rootAny_straightPhysical_internal_center_noedge p i v u.val) ((rootAny_sector_edge_cover_general p _ _).mpr ⟨i,h⟩)
      simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,selectedStraightPhysicalRetainedVertex,
        selectedStraightPhysicalRetainedC,hno] <;> rfl
  · rw [loadedShift_safe_replace_inside (p.part i) (straightPhysicalGlobalSet a b) (selectedStraightPhysicalBlockVertex p i)
        (.inr u) (.inr v)
        (selectedStraightPhysicalRetained_mem_global a b i u) (selectedStraightPhysicalRetained_mem_global a b i v) θ φ W W' r r' t,
        Matrix.fromBlocks_apply₂₂,loadedShift_as_weighted,loadedShift_as_weighted]
    by_cases h : u=v <;> simp [WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockVertex,h]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
open Astra2.BenzenoidOneInterior

/-- Only the two original retained boundary ports receive a Schur
load from the actual sector interior. The selected centers have
identically zero interior couplings. -/
theorem selectedStraightPhysicalRetainedCoupling_product {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ : Vertex → Vertex→ℝ) (t : ℝ)
    (X : Matrix (rootAny_straightPhysicalInterior p i) (rootAny_straightPhysicalInterior p i) ℂ) :
    selectedStraightPhysicalRetainedC p i θ t*X*selectedStraightPhysicalRetainedB p i θ t =
      Matrix.fromBlocks (rootAny_straightPhysicalC p i θ t*X*rootAny_straightPhysicalB p i θ t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
  classical
  have hC (j : Fin 2) (k : rootAny_straightPhysicalInterior p i) :
      (selectedStraightPhysicalRetainedC p i θ t*X) (.inl j) k=(rootAny_straightPhysicalC p i θ t*X) j k := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    rfl
  have hC0 (j : SelectedStraightPhysicalSectorCenter i) (k : rootAny_straightPhysicalInterior p i) :
      (selectedStraightPhysicalRetainedC p i θ t*X) (.inr j) k=0 := by
    rw [Matrix.mul_apply]
    change (∑ u, (0:ℂ)*X u k)=0
    simp
  ext j k
  rcases j with j|j <;> rcases k with k|k
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₁₁,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro u hu
    rw [hC]
    rfl
  · simp [Matrix.mul_apply,selectedStraightPhysicalRetainedB]
  · rw [Matrix.mul_apply,Matrix.fromBlocks_apply₂₁]
    simp [hC0]
  · simp [Matrix.mul_apply,selectedStraightPhysicalRetainedB]

/-- First eliminate the true physical sector interior. Its same
Schur block is retained under arbitrary modifications of the
center-star submatrix; all new loads act on the actual root cell. -/
theorem selectedStraightPhysicalWholeSector_schur {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (θ φ W W' : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (hW : ∀ u v,W v u=W u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u)
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j)) (t : ℝ) :
    let U := straightPhysicalGlobalSet a b
    (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t).det =
      (rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (loadedShift (p.part i) φ W' r' (selectedStraightPhysicalRetainedVertex a b i) t+
        Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
          (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det := by
  classical
  dsimp only
  let U := straightPhysicalGlobalSet a b
  let M := loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
      (replaceSafeDiagonal U r r') (Subtype.val : verts (p.part i) → Vertex) t
  change M.det=_
  have hM : M.submatrix (selectedStraightPhysicalBlockEquiv p i) (selectedStraightPhysicalBlockEquiv p i)=
      loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W W')
        (replaceSafeDiagonal U r r') (selectedStraightPhysicalBlockVertex p i) t := by
    unfold M
    rw [loadedShift_as_weighted,loadedShift_as_weighted]
    ext u v
    simp [Matrix.submatrix_apply,WeightedDet.weightedPhaseMatrix,selectedStraightPhysicalBlockEquiv_val,
      (selectedStraightPhysicalBlockEquiv p i).injective.eq_iff]
  have hD : IsUnit (rootAny_loadedStraightPhysicalD p i θ W r t) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (ne_of_gt (rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t)))
  rw [←Matrix.det_submatrix_equiv_self (selectedStraightPhysicalBlockEquiv p i),hM,
    selectedStraightPhysicalWholeSector_fromBlocks p i θ φ W W' hθ r r' hport t,
    det_sector_schur _ _ _ _ hD,selectedStraightPhysicalRetainedCoupling_product]
  have hs : - (rootAny_straightPhysicalC p i θ t*(rootAny_loadedStraightPhysicalD p i θ W r t)⁻¹*
      rootAny_straightPhysicalB p i θ t)=rootAny_loadedStraightPhysicalS p i θ W r t := by
    rw [rootAny_loadedStraightPhysicalS_eq]
    simp [Matrix.neg_mul]
  congr 2
  rw [sub_eq_add_neg]
  ext u v
  rcases u with u|u <;> rcases v with v|v <;>
    simp [Matrix.sub_apply,Matrix.add_apply,←hs,Matrix.neg_apply]

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix

/-- Apply the exact strong physical determinant comparison of the
actual smaller sector with an arbitrary safely modified retained
star matrix. This represents every allowable outside load by actual
physical amplitudes and diagonal masses before eliminating the
selected centers. No catacondensed supposition on the sector or
artificial enlargement of its vertex set is used. -/
theorem selected_straightPhysical_generic_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (M : Matrix (Fin 2⊕SelectedStraightPhysicalSectorCenter i) (Fin 2⊕SelectedStraightPhysicalSectorCenter i) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStraightPhysicalRetainedVertex a b i j) (selectedStraightPhysicalRetainedVertex a b i k) → M j k=0) :
    ((rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
        (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0).det).re := by
  classical
  let f := selectedStraightPhysicalRetainedVertex a b i
  have hf : Function.Injective f := by
    intro j k h
    have H : (Sum.inr j : rootAny_straightPhysicalInterior p i⊕(Fin 2⊕SelectedStraightPhysicalSectorCenter i))=Sum.inr k := by
      apply (selectedStraightPhysicalBlockEquiv p i).injective
      apply Subtype.ext
      simpa only [selectedStraightPhysicalBlockEquiv_val,selectedStraightPhysicalBlockVertex,Sum.elim_inr] using h
    exact Sum.inr.inj H
  obtain ⟨φ,X,ρ,hφ,hX,hnX,hρ,hM,hM'⟩ :=
    physical_retained_matrix_realization (p.part i) f hf M hdiag hskew hzero t ht
  let U := straightPhysicalGlobalSet a b
  let F := replaceSafePair U θ φ
  let A := replaceSafePair U W X
  let A' := replaceSafePair U W' X
  let R := replaceSafeDiagonal U r ρ
  let R' := replaceSafeDiagonal U r' ρ
  have hF := replaceSafePair_antisymm U θ φ hθ hφ
  have hA := replaceSafePair_symm U W X hW hX
  have hA' := replaceSafePair_symm U W' X hW' hX
  have hAn := replaceSafePair_nonneg U W X hn hnX
  have hAle := replaceSafePair_mono U W W' X X hwle (fun _ _=>le_rfl)
  have hR := replaceSafeDiagonal_ge_one U r ρ hr hρ
  have hRle := replaceSafeDiagonal_mono U r r' ρ ρ hrle (fun _=>le_rfl)
  have hr' (u : Vertex) : 1 ≤ r' u := (hr u).trans (hrle u)
  have hR' (u : Vertex) : 1 ≤ R' u := (hR u).trans (hRle u)
  have H := hg F hF A A' hA hA' hAn hAle R R' hR hRle
    (replaceSafe_coreProtected U hsafe W X r ρ hp)
    (replaceSafe_coreProtected U hsafe W' X r' ρ hp') t ht
  have hpos (ϕ : Vertex → Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (B : Vertex → Vertex→ℝ) (hB : ∀ u v,B v u=B u v)
      (P : Vertex→ℝ) (hP : ∀ u,1 ≤ P u) :
      0<(loadedShift (p.part i) ϕ B P (Subtype.val : verts (p.part i) → Vertex) t).det :=
    weightedShift_det_positive (loadedAdj (p.part i) ϕ B Subtype.val) _
      (fun z=>by dsimp;linarith [hP z.val]) (fun z : verts (p.part i)=>z.val.2.2) false
      (loadedAdj_hermitian (p.part i) ϕ hϕ B hB Subtype.val)
      (loadedAdj_same_color (p.part i) ϕ B Subtype.val) t
  rw [complex_norm_eq_re_of_nonneg _ (hpos F hF A hA R hR).le,
    complex_norm_eq_re_of_nonneg _ (hpos (fun _ _=>0) (by simp) A' hA' R' hR').le] at H
  have hL := selectedStraightPhysicalWholeSector_schur p i θ φ W X hθ hW r ρ hr hport t
  have hQ := selectedStraightPhysicalWholeSector_schur p i (fun _ _=>0) (fun _ _=>0) W' X
    (by simp) hW' r' ρ hr' hport' t
  dsimp only at hL hQ
  have hθ0 : replaceSafePair U (fun _ _=>0) (fun _ _=>0)=(fun _ _=>0) := by
    funext u v
    simp [replaceSafePair]
  have hM0 : loadedShift (p.part i) (fun _ _=>0) X ρ (selectedStraightPhysicalRetainedVertex a b i) t=
      phaseFreeRetainedMatrix M := hM'
  change loadedShift (p.part i) φ X ρ (selectedStraightPhysicalRetainedVertex a b i) t=M at hM
  rw [hM] at hL
  rw [hM0,hθ0] at hQ
  change (loadedShift (p.part i) (replaceSafePair U θ φ) (replaceSafePair U W X)
    (replaceSafeDiagonal U r ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re ≤
    (loadedShift (p.part i) (fun _ _=>0) (replaceSafePair U W' X)
      (replaceSafeDiagonal U r' ρ) (Subtype.val : verts (p.part i) → Vertex) t).det.re at H
  rw [hL,hQ] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidOneInterior Matrix
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_straightPhysical_reindexed_sector_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : SelectedStraightPhysicalSectorCenter i ≃ κ)
    (M : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ)
    (hdiag : ∀ j,1 ≤ (M j j).re ∧ (M j j).im=0)
    (hskew : ∀ j k,j≠k → M k j= -star (M j k))
    (hzero : ∀ j k,j≠k→¬IsEdge (p.part i)
      (selectedStraightPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm j))
      (selectedStraightPhysicalRetainedVertex a b i ((Equiv.sumCongr (Equiv.refl _) e).symm k)) → M j k=0) :
    ((rootAny_loadedStraightPhysicalD p i θ W r t).det*
      (M+Matrix.fromBlocks (rootAny_loadedStraightPhysicalS p i θ W r t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re ≤
    ((rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det*
      (phaseFreeRetainedMatrix M+Matrix.fromBlocks
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t)
        (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).det).re := by
  classical
  let E : (Fin 2⊕SelectedStraightPhysicalSectorCenter i)≃(Fin 2⊕κ) :=
    Equiv.sumCongr (Equiv.refl _) e
  have hd (j : Fin 2⊕SelectedStraightPhysicalSectorCenter i) := hdiag (E j)
  have hs (j k : Fin 2⊕SelectedStraightPhysicalSectorCenter i) (h : j≠k) :=
    hskew (E j) (E k) (fun he=>h (E.injective he))
  have hz (j k : Fin 2⊕SelectedStraightPhysicalSectorCenter i) (h : j≠k)
      (hn : ¬IsEdge (p.part i) (selectedStraightPhysicalRetainedVertex a b i j)
        (selectedStraightPhysicalRetainedVertex a b i k)) :
      M.submatrix E E j k=0 := by
    change M (E j) (E k)=0
    exact hzero (E j) (E k) (fun he=>h (E.injective he))
      (by
        change ¬ IsEdge (p.part i)
          (selectedStraightPhysicalRetainedVertex a b i (E.symm (E j)))
          (selectedStraightPhysicalRetainedVertex a b i (E.symm (E k)))
        simpa only [Equiv.symm_apply_apply] using hn)
  have H := selected_straightPhysical_generic_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (M.submatrix E E) hd hs hz
  have hblock (S : Matrix (Fin 2) (Fin 2) ℂ) :
      (Matrix.fromBlocks S (0 : Matrix (Fin 2) κ ℂ) (0 : Matrix κ (Fin 2) ℂ) 0).submatrix E E =
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (SelectedStraightPhysicalSectorCenter i) ℂ)
          (0 : Matrix (SelectedStraightPhysicalSectorCenter i) (Fin 2) ℂ) 0 := by
    ext j k
    rcases j with j|j <;> rcases k with k|k <;> simp [E,Matrix.submatrix_apply]
  have hadd (A B : Matrix (Fin 2⊕κ) (Fin 2⊕κ) ℂ) :
      A.submatrix E E+B.submatrix E E=(A+B).submatrix E E := rfl
  rw [phaseFreeRetained_submatrix_equiv,←hblock,←hblock,hadd,hadd,
      Matrix.det_submatrix_equiv_self,Matrix.det_submatrix_equiv_self] at H
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix
def selectedStraightPhysicalTipCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=1) :
    SelectedStraightPhysicalSectorCenter i ≃ Unit where
  toFun := fun _=>()
  invFun := fun _=>⟨straightPhysicalPortCenter (straightPhysicalEnds i 0),by fin_cases i <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=1 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalPortCenter (straightPhysicalEnds i 0)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by intro k;cases k;rfl

lemma selectedStraightPhysicalTipCenter_val (i : Fin 6) (hi : straightPhysicalSectorKind i=1) (j : Fin 2) :
    ((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val = straightPhysicalPortCenter (straightPhysicalEnds i j) := by
  fin_cases i <;> fin_cases j <;> first | contradiction | rfl

def selectedStraightPhysicalCrossCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=2) :
    SelectedStraightPhysicalSectorCenter i ≃ Fin 2 where
  toFun := fun k=>if k.val=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else 1
  invFun := fun k=>⟨straightPhysicalPortCenter (straightPhysicalEnds i k),by
    fin_cases i <;> fin_cases k <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=2 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalPortCenter (straightPhysicalEnds i (if k=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else 1))=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro k
    fin_cases i <;> fin_cases k <;> first | contradiction | rfl

def straightPhysicalMiddleCenter (i : Fin 6) : Fin 4 := ![0,0,0,0,3,0] i
def straightPhysicalMiddleCenterIndex (i : Fin 6) (j : Fin 3) : Fin 4 :=
  ![straightPhysicalPortCenter (straightPhysicalEnds i 0),straightPhysicalMiddleCenter i,
    straightPhysicalPortCenter (straightPhysicalEnds i 1)] j
def selectedStraightPhysicalMiddleCenterEquiv (i : Fin 6) (hi : straightPhysicalSectorKind i=3) :
    SelectedStraightPhysicalSectorCenter i ≃ Fin 3 where
  toFun := fun k=>if k.val=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else if k.val=straightPhysicalMiddleCenter i then 1 else 2
  invFun := fun j=>⟨straightPhysicalMiddleCenterIndex i j,by fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
  left_inv := by
    rintro ⟨k,hk⟩
    apply Subtype.ext
    have h : ∀ (i : Fin 6),straightPhysicalSectorKind i=3 → ∀ (k : Fin 4),
        i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] k →
        straightPhysicalMiddleCenterIndex i (if k=straightPhysicalPortCenter (straightPhysicalEnds i 0) then 0 else if k=straightPhysicalMiddleCenter i then 1 else 2)=k := by decide +kernel
    exact h i hi k hk
  right_inv := by
    intro j
    fin_cases i <;> fin_cases j <;> first | contradiction | rfl
lemma straightPhysical_port_center_root_mem (a b : ℤ) (i : Fin 6) (j : Fin 2) :
    straightPhysicalRoot a b i∈cellsOf (straightPhysicalCenter a b (straightPhysicalPortCenter (straightPhysicalEnds i j))) := by
  apply (straightPhysical_center_root_iff a b i _).mpr
  have h : ∀ (i : Fin 6) (j : Fin 2),
      i∈![({1,3,4}:Finset (Fin 6)),{0,1,3},{2,4,5},{1,2,4}] (straightPhysicalPortCenter (straightPhysicalEnds i j)) := by decide +kernel
  exact h i j

lemma straightPhysical_sector_retained_spoke {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6) (j : Fin 2) :
    IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j))
      (straightPhysicalCenter a b (straightPhysicalPortCenter (straightPhysicalEnds i j))) := by
  have hl := lace_symm ((straightPhysicalPort_center_lace_iff a b (straightPhysicalEnds i j) _).mpr rfl)
  have hc : straightPhysicalRoot a b i∈cellsOf (straightPhysicalPort a b (straightPhysicalEnds i j)) :=
    (straightPhysicalPort_root_iff a b i _).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr ⟨hc,straightPhysical_port_center_root_mem a b i j⟩,p.root_mem i⟩⟩

lemma straightPhysical_sector_retained_center_edge {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (j k : SelectedStraightPhysicalSectorCenter i)
    (hl : lace (straightPhysicalCenter a b j.val) (straightPhysicalCenter a b k.val)) :
    IsEdge (p.part i) (straightPhysicalCenter a b j.val) (straightPhysicalCenter a b k.val) := by
  exact ⟨hl.1,hl.2,⟨_,Finset.mem_inter.mpr
    ⟨(straightPhysical_center_root_iff a b i j.val).mpr j.property,(straightPhysical_center_root_iff a b i k.val).mpr k.property⟩,
    p.root_mem i⟩⟩

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidOneInterior.Geometry.FluxHex
open scoped Matrix ComplexOrder

/-- The selected middle root sees the actual four-edge path via its
three selected original centers. Endpoint amplitudes may differ;
both interior bonds have amplitude q. -/
noncomputable def triplePathRetainedMatrix (q x y φ : ℝ) :
    Matrix (Fin 2 ⊕ Fin 3) (Fin 2 ⊕ Fin 3) ℂ :=
  Matrix.fromBlocks (1:Matrix (Fin 2) (Fin 2) ℂ)
    (tripleChainB x y φ) (tripleChainC x y φ) (centerTripleMatrix q)

theorem triplePathRetained_det (S : Matrix (Fin 2) (Fin 2) ℂ)
    (q x y φ : ℝ) :
    (triplePathRetainedMatrix q x y φ +
      Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
        (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det =
      ((1+2*q^2:ℝ):ℂ)*(1+S+tripleChainOutside q x y φ).det := by
  have hd : IsUnit (centerTripleMatrix q).det := by
    rw [centerTriple_det]
    exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (show (1+2*q^2:ℝ)≠0 by positivity))
  letI : Invertible (centerTripleMatrix q) := Matrix.invertibleOfIsUnitDet _ hd
  rw [triplePathRetainedMatrix,Matrix.fromBlocks_add]
  simp only [add_zero]
  rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv,centerTriple_det]
  unfold tripleChainOutside
  rw [sub_eq_add_neg]

theorem triplePathRetained_phaseFree (q x y φ : ℝ) (hq : 0 ≤ q) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phaseFreeRetainedMatrix (triplePathRetainedMatrix q x y φ) =
      triplePathRetainedMatrix q x y 0 := by
  have hnφ (ψ : ℝ) : ‖phase ψ‖=1 := by
    simp [phase,Complex.norm_exp,Complex.mul_re]
  have hD : phaseFreeRetainedMatrix (centerTripleMatrix q)=centerTripleMatrix q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [phaseFreeRetainedMatrix,centerTripleMatrix,norm_mul,Complex.norm_real,Real.norm_of_nonneg hq]
  have hB : imaginaryAmplitudeMatrix (tripleChainB x y φ)=tripleChainB x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,tripleChainB,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hC : imaginaryAmplitudeMatrix (tripleChainC x y φ)=tripleChainC x y 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [imaginaryAmplitudeMatrix,tripleChainC,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg hx,Real.norm_of_nonneg hy,hnφ,phase_zero]
  have hI : phaseFreeRetainedMatrix (1:Matrix (Fin 2) (Fin 2) ℂ)=1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [phaseFreeRetainedMatrix,Matrix.one_apply]
  simp only [triplePathRetainedMatrix,phaseFreeRetained_fromBlocks,hI,hB,hC,hD]

theorem triplePathRetained_valid (q x y φ : ℝ) :
    (∀ i,1 ≤ (triplePathRetainedMatrix q x y φ i i).re ∧
        (triplePathRetainedMatrix q x y φ i i).im=0) ∧
    (∀ i j,i≠j → triplePathRetainedMatrix q x y φ j i =
        -star (triplePathRetainedMatrix q x y φ i j)) ∧
    (∀ i j : Fin 2,i≠j → triplePathRetainedMatrix q x y φ (.inl i) (.inl j)=0) := by
  constructor
  · intro j
    rcases j with j|j
    · fin_cases j <;> simp [triplePathRetainedMatrix,Matrix.one_apply]
    · fin_cases j <;> simp [triplePathRetainedMatrix,centerTripleMatrix]
  constructor
  · intro i j h
    rcases i with i|i <;> rcases j with j|j <;>
      fin_cases i <;> fin_cases j <;>
      simp_all [triplePathRetainedMatrix,centerTripleMatrix,tripleChainB,tripleChainC,
        Matrix.one_apply,star_mul,phase_star,Complex.star_def,Complex.conj_I,
        Complex.conj_ofReal] <;> ring
  · intro i j h
    simp [triplePathRetainedMatrix,Matrix.one_apply,h]

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- Both true endpoint stars use only the two actual physical spokes
of their own selected center. -/
theorem selected_straightPhysical_star_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=1)
    (x y d φ : ℝ) (hd : 0 ≤ d) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalTipCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairStarRetainedMatrix x y d φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairStarRetained_valid x y d φ hd).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · cases k
    apply False.elim
    apply hn
    change IsEdge (p.part i) (straightPhysicalPort a b (straightPhysicalEnds i j))
      (straightPhysicalCenter a b (((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val))
    rw [selectedStraightPhysicalTipCenter_val i hi j]
    exact straightPhysical_sector_retained_spoke p i j
  · cases j
    apply False.elim
    apply hn
    change IsEdge (p.part i) (straightPhysicalCenter a b (((selectedStraightPhysicalTipCenterEquiv i hi).symm ()).val))
      (straightPhysicalPort a b (straightPhysicalEnds i k))
    rw [selectedStraightPhysicalTipCenter_val i hi k]
    exact physical_edge_symm (straightPhysical_sector_retained_spoke p i k)
  · cases j;cases k;exact (hjk rfl).elim

theorem selected_straightPhysical_cross_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=2)
    (q x d e φ : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalCrossCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      pairPathRetainedMatrix q x d e φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (pairPathRetained_valid q x d e φ hd he).2.2.1 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (straightPhysical_sector_retained_spoke p i j))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 j k h).1
  · by_cases h : j=k
    · subst k
      exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i j)))
    · exact ((pairPathRetained_valid q x d e φ hd he).2.2.2 k j (Ne.symm h)).2
  · apply False.elim
    apply hn
    change IsEdge (p.part i)
      (straightPhysicalCenter a b ((selectedStraightPhysicalCrossCenterEquiv i hi).symm j).val)
      (straightPhysicalCenter a b ((selectedStraightPhysicalCrossCenterEquiv i hi).symm k).val)
    apply straightPhysical_sector_retained_center_edge p i
    apply (straightPhysicalCenter_lace_iff a b _ _).mpr
    have hv (j : Fin 2) : ((selectedStraightPhysicalCrossCenterEquiv i hi).symm j).val =
        straightPhysicalPortCenter (straightPhysicalEnds i j) := rfl
    simp only [hv]
    have hne : j≠k := fun h=>hjk (congrArg Sum.inr h)
    have h : ∀ (i : Fin 6) (j k : Fin 2),
        straightPhysicalSectorKind i=2 → j≠k →
        let u := straightPhysicalPortCenter (straightPhysicalEnds i j)
        let v := straightPhysicalPortCenter (straightPhysicalEnds i k)
        (u=0 ∧ v=1) ∨ (u=1 ∧ v=0) ∨ (u=0 ∧ v=3) ∨ (u=3 ∧ v=0) ∨ (u=2 ∧ v=3) ∨ (u=3 ∧ v=2) := by decide +kernel
    exact h i j k hi hne

/-- Every nonzero edge of the actual four-edge retained path on the
middle root exists in that original root cell with its exact labels. -/
theorem selected_straightPhysical_middle_physical_support {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=3) (q x y φ : ℝ) :
    let E := Equiv.sumCongr (Equiv.refl (Fin 2)) (selectedStraightPhysicalMiddleCenterEquiv i hi)
    let f := (selectedStraightPhysicalRetainedVertex a b i) ∘ E.symm
    ∀ j k,j≠k→¬IsEdge (p.part i) (f j) (f k)→
      triplePathRetainedMatrix q x y φ j k=0 := by
  classical
  dsimp only
  intro j k hjk hn
  rcases j with j|j <;> rcases k with k|k
  · exact (triplePathRetained_valid q x y φ).2.2 _ _ (fun h=>hjk (congrArg Sum.inl h))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (straightPhysical_sector_retained_spoke p i 0))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (straightPhysical_sector_retained_spoke p i 1))
  · fin_cases j <;> fin_cases k
    · exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i 0)))
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn (physical_edge_symm (straightPhysical_sector_retained_spoke p i 1)))
  · fin_cases j <;> fin_cases k
    all_goals first
      | exact (hjk rfl).elim
      | rfl
      | apply False.elim
        apply hn
        apply straightPhysical_sector_retained_center_edge p i
        apply (straightPhysicalCenter_lace_iff a b _ _).mpr
        have hv (j : Fin 3) : ((selectedStraightPhysicalMiddleCenterEquiv i hi).symm j).val =
            straightPhysicalMiddleCenterIndex i j := rfl
        simp only [hv]
        fin_cases i <;> first | contradiction | decide

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

/-- On a genuine smaller rooted sector, the strong weighted physical
zero-phase comparison implies comparison against *every* admissible
same-colour two-port exterior. The artificial star weights only modify
the actual selected center and its actual spokes, all safe vertices. -/
theorem selected_straightPhysical_same_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=1) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+alignedSamePort T).det.re := by
  apply arbitrary_same_load_of_star_comparison _ _ _ _ _ T hT
  intro x y d φ hx hy hd
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalTipCenterEquiv i hi)
    (pairStarRetainedMatrix x y d φ) (pairStarRetained_valid x y d φ hd).1
    (pairStarRetained_valid x y d φ hd).2.1
    (selected_straightPhysical_star_physical_support p i hi x y d φ hd)
  rw [pairStarRetained_phaseFree x y d φ hx hy] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
/-- A genuine shared-root sector sees its two actual opposite-colour
ports and the actual selected three-edge central path. Fine physical
path realizations yield the exact general exterior by continuity. -/
theorem selected_straightPhysical_cross_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=2) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hdiag : ∀ i,0 ≤ T i i)
    (hskew : star (T 1 0)= -T 0 1) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+
          (!![T 0 0,-Complex.I*(‖T 0 1‖:ℂ);
            -Complex.I*(‖T 0 1‖:ℂ),T 1 1] : Matrix (Fin 2) (Fin 2) ℂ)).det.re := by
  apply arbitrary_opposite_load_of_path_comparison _ _ _ _ _ T hdiag hskew
  intro q x d e φ hq hx hd he
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalCrossCenterEquiv i hi)
    (pairPathRetainedMatrix q x d e φ) (pairPathRetained_valid q x d e φ hd he).1
    (pairPathRetained_valid q x d e φ hd he).2.1
    (selected_straightPhysical_cross_physical_support p i hi q x d e φ hd he)
  rw [pairPathRetained_phaseFree q x d e φ hq.le hx] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix ComplexOrder

/-- Coincident actual original exterior neighbors force equality of both
diagonal increments and the cross modulus, not merely a generic PSD
inequality. This is the essential star's positive middle-sector mass. -/
theorem starCoincident_exact_mass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (r : ι → ℝ) (hr : ∀ i,1 ≤ r i)
    (color : ι → Bool) (s : Bool) (hA : A.IsHermitian)
    (hz : ∀ i j,color i=color j→A i j=0) (t : ℝ)
    (e : Fin 2 → ι) (he : e 0=e 1) (z : Fin 2 → ℂ) (hm : ∀ i,‖z i‖=1) :
    let D := weightedShift A r t
    let d := dataOf D.det.re (effectiveSector e z D t)
    d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  dsimp only
  let D := weightedShift A r t
  let P := D⁻¹.submatrix e e
  have E : effectiveSector e z D t=gramSector P z (t^2) := by
    ext i j
    rw [effectiveSector_apply]
    rfl
  have H := weighted_inverse_diagonal_nonneg A r (fun i=>by linarith [hr i]) color s hA hz t (e 0)
  have hpos : 0 ≤ D⁻¹ (e 0) (e 0) := H
  obtain ⟨hre,him⟩ := RCLike.nonneg_iff.mp hpos
  have hre' : 0≤(D⁻¹ (e 0) (e 0)).re := hre
  have hreal : D⁻¹ (e 0) (e 0) = (((D⁻¹ (e 0) (e 0)).re:ℝ):ℂ) := by
    apply Complex.ext
    · simp
    · simpa using him
  have hnorm : ‖D⁻¹ (e 0) (e 0)‖ = (D⁻¹ (e 0) (e 0)).re := by
    calc
      _ = ‖(((D⁻¹ (e 0) (e 0)).re:ℝ):ℂ)‖ := congrArg norm hreal
      _ = _ := by rw [Complex.norm_real,Real.norm_of_nonneg hre']
  have G0 := gramSector_diag P z (t^2) hm 0
  have G1 := gramSector_diag P z (t^2) hm 1
  have Gn := gramSector_norm P z (t^2) (sq_nonneg t) hm 0 1
  have hb := weighted_effective_all_port_bound A r hr color s hA hz t e z hm
  change (effectiveSector e z D t 0 0).re=‖effectiveSector e z D t 0 1‖ ∧
    (effectiveSector e z D t 1 1).re=‖effectiveSector e z D t 0 1‖ ∧
    0≤‖effectiveSector e z D t 0 1‖ ∧ ‖effectiveSector e z D t 0 1‖≤t^2
  refine ⟨?_,?_,norm_nonneg _,hb⟩
  · rw [E,G0,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  · rw [E,G1,Gn]
    simp only [P,Matrix.submatrix_apply,←he,hnorm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

end Astra2.BenzenoidFourAdjacent
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidFourAdjacent

def rootAny_straightPhysicalNextSameColor {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3)
    (j : Fin 2) : {u : rootAny_straightPhysicalInterior p i // ¬u.val.2.2≠(straightPhysicalNext a b i 0).2.2} :=
  ⟨rootAny_straightPhysicalNextInside p i hi j,by
    change ¬(straightPhysicalNext a b i j).2.2≠(straightPhysicalNext a b i 0).2.2
    have H : straightPhysicalSectorKind i≠2 := by rcases hk with h|h <;> rw [h] <;> decide
    have h := (straightPhysicalNext_color a b i hi).mpr H
    fin_cases j <;> simp_all⟩

lemma rootAny_straightPhysicalNextSameColor_inj {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1) :
    Function.Injective (rootAny_straightPhysicalNextSameColor p i hi (Or.inl hk)) := by
  intro j k h
  exact rootAny_straightPhysicalNextInside_injective p i hi (Or.inl hk) (congrArg Subtype.val h)

theorem rootAny_loadedStraightPhysicalSame_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=1)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStraightPhysicalS p i θ W r t).PosSemidef ∧
      (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re
        (rootAny_loadedStraightPhysicalS p i θ W r t)).Valid (t^2) := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  exact weighted_sector_valid (loadedAdj (p.part i) θ W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) (straightPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextSameColor p i hi (Or.inl hk)) (rootAny_straightPhysicalNextSameColor_inj p i hi hk)
    (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedStraightPhysicalCoincident_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (rootAny_loadedStraightPhysicalS p i θ W r t).PosSemidef ∧
      let d := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re
        (rootAny_loadedStraightPhysicalS p i θ W r t)
      d.α=d.b ∧ d.β=d.b ∧ 0≤d.b ∧ d.b≤t^2 := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  let e := rootAny_straightPhysicalNextSameColor p i hi (Or.inr hk)
  constructor
  · exact weighted_coincident_port_sector_psd (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
      (straightPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t e (rootAny_straightPhysicalZ p i hi θ)
  · exact starCoincident_exact_mass (loadedAdj (p.part i) θ W Subtype.val)
      (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
      (straightPhysicalNext a b i 0).2.2
      (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
      (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalNextInside_coincident p i hi hk)
      (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

theorem rootAny_loadedStraightPhysicalCoincident_zero_shape {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=3)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    PositiveSameShape (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W r t)
      (dataOf (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W r t).det.re
        (rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W r t)) 0 := by
  have hp := (rootAny_loadedStraightPhysicalCoincident_valid p i hi hk (fun _ _=>0) (by simp) W hW r hr t).1
  apply positive_same_shape_zero _ _ hp
  rw [rootAny_loadedStraightPhysicalS_active p i hi _ (by simp)]
  convert weighted_coincident_port_zero_cross_nonneg
    (loadedAdj (p.part i) (fun _ _=>0) W Subtype.val) (r ∘ Subtype.val)
    (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2)
    (straightPhysicalNext a b i 0).2.2
    (loadedAdj_hermitian _ _ (by simp) W hW _) (loadedAdj_same_color _ _ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalNextInside_coincident p i hi hk) using 1
  unfold rootAny_loadedStraightPhysicalD rootAny_straightPhysicalZ
  simp [phaseZ,loadedShift]

theorem rootAny_loadedStraightPhysicalCross_valid {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (hk : straightPhysicalSectorKind i=2)
    (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) :
    (∀ j,0≤rootAny_loadedStraightPhysicalS p i θ W r t j j) ∧
    star (rootAny_loadedStraightPhysicalS p i θ W r t 1 0)= -rootAny_loadedStraightPhysicalS p i θ W r t 0 1 ∧
    CrossValid (t^2) (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re (rootAny_loadedStraightPhysicalS p i θ W r t)) ∧
    (dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re (rootAny_loadedStraightPhysicalS p i θ W r t)).b≤t^2 := by
  have hc : (rootAny_straightPhysicalNextInside p i hi 0).val.2.2≠(rootAny_straightPhysicalNextInside p i hi 1).val.2.2 := by
    intro h
    exact (straightPhysicalNext_color a b i hi).mp h hk
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  obtain ⟨h0,h1,h2⟩ := weighted_cross_sector_valid (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _) hc
  refine ⟨h0,h1,h2,?_⟩
  exact weighted_effective_all_port_bound (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t
    (rootAny_straightPhysicalNextInside p i hi) (rootAny_straightPhysicalZ p i hi θ) (fun j=>phaseZ_norm θ _ _)

/-- Genuine physical resolvent contraction bounds every active load
entry, including its diagonal, by t squared. -/
theorem rootAny_loadedStraightPhysical_all_entry_bound {H : Finset Cell} {a b : ℤ}
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H) (i : Fin 6)
    (hi : straightPhysicalActive i) (θ : Vertex → Vertex → ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex → ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex → ℝ) (hr : ∀ u,1 ≤ r u) (t : ℝ) (j k : Fin 2) :
    ‖rootAny_loadedStraightPhysicalS p i θ W r t j k‖≤t^2 := by
  rw [rootAny_loadedStraightPhysicalS_active p i hi θ hθ]
  let e := rootAny_straightPhysicalNextInside p i hi
  let z := rootAny_straightPhysicalZ p i hi θ
  let D := rootAny_loadedStraightPhysicalD p i θ W r t
  let R := D⁻¹.submatrix e e
  have hS : effectiveSector e z D t=gramSector R z (t^2) := by
    ext a b;rw [effectiveSector_apply];rfl
  change ‖effectiveSector e z D t j k‖≤t^2
  rw [hS,gramSector_norm R z _ (sq_nonneg t) (fun l=>phaseZ_norm θ _ _) j k]
  have H := weighted_inverse_all_entry_norm_le_one (loadedAdj (p.part i) θ W Subtype.val)
    (r ∘ Subtype.val) (fun u=>hr u.val) (fun u : rootAny_straightPhysicalInterior p i=>u.val.2.2) false
    (loadedAdj_hermitian _ θ hθ W hW _) (loadedAdj_same_color _ θ W _) t (e j) (e k)
  have H' := mul_le_mul_of_nonneg_left H (sq_nonneg t)
  simpa only [D,R,Matrix.submatrix_apply,mul_one,rootAny_loadedStraightPhysicalD,loadedShift] using H'
end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
open scoped Matrix ComplexOrder

/-- After genuine four-edge physical comparison and cancellation of
the positive equal center factor, every negative-aligned PSD outside
load follows by the same exact zero-diagonal-surplus limit. -/
theorem arbitrary_negative_load_of_schur_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(1+S+tripleChainOutside q x y φ).det.re ≤
      D'*(1+S'+tripleChainOutside q x y 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply Astra2.BenzenoidOneInterior.Geometry.FluxHex.determinant_comparison_zero_diagonal_limit
  intro ε hε
  obtain ⟨q,x,y,φ,hq,hx,hy,hreal,hzero⟩ :=
    arbitrary_negative_same_load_phase_realization T hT ε hε
  have H := h q x y φ hq hx hy
  rw [hreal,hzero,←add_assoc,←add_assoc] at H
  exact H

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidThreeAdjacent
open Matrix
open scoped Matrix ComplexOrder

/-- All actual retained four-edge path comparisons are sufficient for
arbitrary PSD negative-aligned outside loads at the middle root. -/
theorem arbitrary_negative_load_of_retained_path_comparison (D D' : ℝ)
    (S S' : Matrix (Fin 2) (Fin 2) ℂ)
    (h : ∀ q x y φ : ℝ,0 ≤ q→0 ≤ x→0 ≤ y→
      D*(triplePathRetainedMatrix q x y φ+
        Matrix.fromBlocks S (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re ≤
      D'*(triplePathRetainedMatrix q x y 0+
        Matrix.fromBlocks S' (0 : Matrix (Fin 2) (Fin 3) ℂ)
          (0 : Matrix (Fin 3) (Fin 2) ℂ) 0).det.re)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    D*(1+S+T).det.re ≤ D'*(1+S'+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_schur_path_comparison D D' S S' _ T hT
  intro q x y φ hq hx hy
  have H := h q x y φ hq hx hy
  rw [triplePathRetained_det,triplePathRetained_det] at H
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at H
  have hpos : 0 < 1+2*q^2 := by positivity
  apply le_of_mul_le_mul_left ?_ hpos
  calc
    _ = D*((1+2*q^2)*(1+S+tripleChainOutside q x y φ).det.re) := by ring
    _ ≤ D'*((1+2*q^2)*(1+S'+tripleChainOutside q x y 0).det.re) := H
    _ = _ := by ring

end Astra2.BenzenoidThreeAdjacent
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Matrix Astra2.BenzenoidOneInterior Astra2.BenzenoidSeparated Astra2.BenzenoidThreeAdjacent
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open scoped Matrix ComplexOrder

theorem selected_straightPhysical_middle_load_compare {H : Finset Cell}
    {a b : ℤ} (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (i : Fin 6) (hi : straightPhysicalSectorKind i=3) (hg : GoodLoadedBody (p.part i))
    (hsafe : ∀ u∈straightPhysicalGlobalSet a b,awayFromCores (p.part i) u)
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W W' : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (hW' : ∀ u v,W' v u=W' u v) (hn : ∀ u v,0 ≤ W u v)
    (hwle : ∀ u v,W u v ≤ W' u v)
    (r r' : Vertex→ℝ) (hr : ∀ u,1 ≤ r u) (hrle : ∀ u,r u ≤ r' u)
    (hp : coreProtected (p.part i) W r) (hp' : coreProtected (p.part i) W' r')
    (hport : ∀ j,unloadedAt W r (straightPhysicalPort a b j))
    (hport' : ∀ j,unloadedAt W' r' (straightPhysicalPort a b j))
    (t : ℝ) (ht : 0<t)
    (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T.PosSemidef) :
    (rootAny_loadedStraightPhysicalD p i θ W r t).det.re*(1+rootAny_loadedStraightPhysicalS p i θ W r t+T).det.re ≤
      (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.re*
        (1+rootAny_loadedStraightPhysicalS p i (fun _ _=>0) W' r' t+alignedNegativePort T).det.re := by
  apply arbitrary_negative_load_of_retained_path_comparison _ _ _ _ _ T hT
  intro q x y φ hq hx hy
  have hp0 := rootAny_loadedStraightPhysicalD_pos p i θ hθ W hW r hr t
  have hp1 := rootAny_loadedStraightPhysicalD_pos p i (fun _ _=>0) (by simp) W' hW' r'
    (fun u=>(hr u).trans (hrle u)) t
  have H := selected_straightPhysical_reindexed_sector_compare p i hg hsafe θ hθ W W' hW hW' hn
    hwle r r' hr hrle hp hp' hport hport' t ht (selectedStraightPhysicalMiddleCenterEquiv i hi)
    (triplePathRetainedMatrix q x y φ) (triplePathRetained_valid q x y φ).1
    (triplePathRetained_valid q x y φ).2.1
    (selected_straightPhysical_middle_physical_support p i hi q x y φ)
  rw [triplePathRetained_phaseFree q x y φ hq hx hy] at H
  have hi0 : (rootAny_loadedStraightPhysicalD p i θ W r t).det.im=0 := (RCLike.pos_iff.mp hp0).2
  have hi1 : (rootAny_loadedStraightPhysicalD p i (fun _ _=>0) W' r' t).det.im=0 := (RCLike.pos_iff.mp hp1).2
  simpa only [Complex.mul_re,hi0,hi1,zero_mul,sub_zero] using H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section

namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Astra2.BenzenoidThreeAdjacent Astra2.BenzenoidSeparated Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix ComplexOrder BigOperators

/-- All six real exterior sectors have the exact physical load
signature and normalized modulus bounds. Only the same-colour
distinct endpoints supply PSD gaps and half bounds. -/
theorem straightPhysical_sector_real_data {H : Finset Cell} {a b : ℤ}
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (θ : Vertex → Vertex→ℝ) (hθ : ∀ u v,θ v u= -θ u v)
    (W : Vertex → Vertex→ℝ) (hW : ∀ u v,W v u=W u v)
    (r : Vertex→ℝ) (hr : ∀ u,1≤r u) (t : ℝ) (i : Fin 6) :
    let T := rootAny_loadedStraightPhysicalS p i θ W r t
    let q := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re T
    AnyPhysicalLoadValid (fun j=>(straightPhysicalVertex a b
      (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2) T ∧
    PathPortBounds (t^2) q ∧
    (straightPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (straightPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2) := by
  let T := rootAny_loadedStraightPhysicalS p i θ W r t
  let q := dataOf (rootAny_loadedStraightPhysicalD p i θ W r t).det.re T
  let c (j : Fin 2) := (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  change AnyPhysicalLoadValid c T ∧ PathPortBounds (t^2) q ∧
    (straightPhysicalSectorKind i=1 → q.Valid (t^2)) ∧
    (straightPhysicalSectorKind i=3 → q.α=q.b ∧ q.β=q.b ∧ 0≤q.b ∧ q.b≤t^2)
  have hc : c 0=c 1 ↔ straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 :=
    straightPhysicalSectorRetained_colour a b i
  have hb (hi : straightPhysicalActive i) (j l : Fin 2) : ‖T j l‖≤t^2 :=
    rootAny_loadedStraightPhysical_all_entry_bound p i hi θ hθ W hW r hr t j l
  have ha (hi : straightPhysicalActive i) : q.α≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 0 0))
  have hβ (hi : straightPhysicalActive i) : q.β≤t^2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (hb hi 1 1))
  have hkall : ∀ j : Fin 6,straightPhysicalSectorKind j=0∨straightPhysicalSectorKind j=1∨
      straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
  rcases hkall i with hk|hk|hk|hk
  · fin_cases i <;> simp [straightPhysicalSectorKind] at hk
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedStraightPhysicalSame_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inl hk)) hp,
      pathPortBounds_of_same (t^2) q hq (sq_nonneg t) (ha hi) (hβ hi),
      fun _=>hq,fun h=>False.elim ((by decide : (1:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hd,hsk,hq,hb'⟩ := rootAny_loadedStraightPhysicalCross_valid p i hi hk θ hθ W hW r hr t
    have he : c 0≠c 1 := by
      intro h;rcases hc.mp h with e|e <;> rw [hk] at e <;> contradiction
    exact ⟨anyPhysicalLoad_of_cross c T he ⟨hd,hsk⟩,
      pathPortBounds_of_cross (t^2) q hq (ha hi) (hβ hi) hb',
      fun h=>False.elim ((by decide : (2:Fin 4)≠1) (hk.symm.trans h)),
      fun h=>False.elim ((by decide : (2:Fin 4)≠3) (hk.symm.trans h))⟩
  · have hi : straightPhysicalActive i := by rw [straightPhysicalActive,hk];decide
    obtain ⟨hp,hq⟩ := rootAny_loadedStraightPhysicalCoincident_valid p i hi hk θ hθ W hW r hr t
    exact ⟨anyPhysicalLoad_of_same_psd c T (hc.mpr (Or.inr hk)) hp,
      pathPortBounds_of_coincident (t^2) q hq.1 hq.2.1 hq.2.2.1 hq.2.2.2,
      fun h=>False.elim ((by decide : (3:Fin 4)≠1) (hk.symm.trans h)),fun _=>hq⟩

/-- Genuine original weighted comparison for any closed four-center
straight core, conditional only on the exact scalar determinant
inequality, using strongly weighted smaller-body comparisons. -/
theorem good_loaded_selected_straightPhysical_join_conditional {H : Finset Cell}
    (hAlign : straightPhysicalScalarAlignClaim) (a b : ℤ)
    (hC : closedFullCluster H (straightPhysicalCluster a b))
    (p : RootedSectorPartitionAny (straightPhysicalRoot a b) H)
    (hpart : ∀ i,IsBenzenoid (p.part i))
    (hgood : ∀ i,GoodLoadedBody (p.part i)) : GoodLoadedBody H := by
  classical
  intro θ hθ W W' hW hW' hn hle r r' hr hrle hp hp' t ht
  have hfull (k : Fin 4) : cellsOf (straightPhysicalCenter a b k)⊆H :=
    straightPhysical_center_full hC k
  have protect (A : Vertex→Vertex→ℝ) (R : Vertex→ℝ) (h : coreProtected H A R) :
      (∀ k,unloadedAt A R (straightPhysicalCenter a b k)) ∧
        ∀ k,unloadedAt A R (straightPhysicalPort a b k) := by
    constructor
    · intro k
      have hk := hfull k
      generalize he : straightPhysicalCenter a b k=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).1
    · intro k
      obtain ⟨j,hj⟩ := straightPhysicalPort_is_center_terminal a b k
      rw [hj]
      have hk := hfull (straightPhysicalPortCenter k)
      generalize he : straightPhysicalCenter a b (straightPhysicalPortCenter k)=w at hk ⊢
      obtain ⟨x,y,s⟩ := w
      exact (h x y s hk).2 j
  obtain ⟨hc,hm⟩ := protect W r hp
  obtain ⟨hc',hm'⟩ := protect W' r' hp'
  have hsub (i : Fin 6) : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
  have hsafe (i : Fin 6) (u : Vertex) (hu' : u∈straightPhysicalGlobalSet a b) :
      awayFromCores (p.part i) u := by
    obtain ⟨k,_,rfl⟩:=Finset.mem_image.mp hu'
    exact straightPhysical_sector_protected_safe hC p i k
  let ψ := straightPhysicalTreePhase a b θ
  let θ₀ : Vertex→Vertex→ℝ := fun _ _=>0
  have hψ := pairGauge_antisymm θ (straightPhysicalTreePotential a b θ) hθ
  have hθ₀ : ∀ u v,θ₀ v u= -θ₀ u v := by simp [θ₀]
  have hgC := straightPhysicalTreePhase_center_zero a b θ hθ
  have hgP := straightPhysicalTreePhase_port_zero a b θ
  have hr' (u : Vertex) : 1≤r' u := (hr u).trans (hrle u)
  have hn' (u v : Vertex) : 0≤W' u v := (hn u v).trans (hle u v)
  have hpos (φ : Vertex→Vertex→ℝ) (hφ : ∀ u v,φ v u= -φ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      0<(loadedShift H φ A R (Subtype.val : verts H→Vertex) t).det :=
    weightedShift_det_positive (loadedAdj H φ A Subtype.val) _
      (fun z=>zero_lt_one.trans_le (hR z.val)) (fun u : verts H=>u.val.2.2) false
      (loadedAdj_hermitian H φ hφ A hA Subtype.val)
      (loadedAdj_same_color H φ A Subtype.val) t
  rw [←loadedShift_pairGauge_det H θ W r (straightPhysicalTreePotential a b θ) Subtype.val t]
  change ‖(loadedShift H ψ W r Subtype.val t).det‖≤‖(loadedShift H θ₀ W' r' Subtype.val t).det‖
  rw [complex_norm_eq_re_of_nonneg _ (hpos ψ hψ W hW r hr).le,
    complex_norm_eq_re_of_nonneg _ (hpos θ₀ hθ₀ W' hW' r' hr').le,
    rootAny_loaded_straightPhysical_full_det_factorization p ψ hψ W hW r hr hc hm t,
    rootAny_loaded_straightPhysical_full_det_factorization p θ₀ hθ₀ W' hW' r' hr' hc' hm' t]
  let S (i : Fin 6) := rootAny_loadedStraightPhysicalS p i ψ W r t
  let S' (i : Fin 6) := rootAny_loadedStraightPhysicalS p i θ₀ W' r' t
  let e (i : Fin 6) := (rootAny_loadedStraightPhysicalD p i ψ W r t).det.re
  let e' (i : Fin 6) := (rootAny_loadedStraightPhysicalD p i θ₀ W' r' t).det.re
  let col (i : Fin 6) (j : Fin 2) := (straightPhysicalVertex a b (straightPhysicalSectorRetainedEquiv i (.inl j))).2.2
  have hcol (i : Fin 6) : col i 0=col i 1 ↔ straightPhysicalSectorKind i=1∨straightPhysicalSectorKind i=3 :=
    straightPhysicalSectorRetained_colour a b i
  have he (i : Fin 6) : 0<e i :=
    (RCLike.pos_iff.mp (rootAny_loadedStraightPhysicalD_pos p i ψ hψ W hW r hr t)).1
  have he' (i : Fin 6) : 0<e' i :=
    (RCLike.pos_iff.mp (rootAny_loadedStraightPhysicalD_pos p i θ₀ hθ₀ W' hW' r' hr' t)).1
  have hdata (i : Fin 6) := straightPhysical_sector_real_data hC p hpart ψ hψ W hW r hr t i
  have hdata' (i : Fin 6) := straightPhysical_sector_real_data hC p hpart θ₀ hθ₀ W' hW' r' hr' t i
  have hS (i : Fin 6) : AnyPhysicalLoadValid (col i) (S i) := (hdata i).1
  have hS' (i : Fin 6) : AnyPhysicalLoadValid (col i) (S' i) := (hdata' i).1
  have hv0 := (hdata' 0).2.2.1 (by decide)
  have hv1 := (hdata' 5).2.2.1 (by decide)
  have hzero : straightPhysicalSectorShapes S' (fun i=>dataOf (e' i) (S' i)) 0 := by
    intro i
    by_cases h1 : straightPhysicalSectorKind i=1
    · simp only [h1,if_true]
      have hpsd := anyPhysicalLoad_same_psd (col i) _ (hS' i) ((hcol i).mpr (Or.inl h1))
      apply same_shape_of_self_load_compare (e' i) (he' i) (S' i) hpsd
      intro T hT
      exact selected_straightPhysical_same_load_compare p i h1 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
        (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
        (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht T hT
    · by_cases h2 : straightPhysicalSectorKind i=2
      · simp only [h1,h2,if_false,if_true]
        have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩ := anyPhysicalLoad_cross_skew (col i) _ (hS' i) hncol
        apply cross_shape_of_self_load_compare (e' i) (he' i) (S' i) hdiag hskew
        exact selected_straightPhysical_cross_load_compare p i h2 (hgood i) (hsafe i) θ₀ hθ₀ W' W' hW' hW' hn'
          (fun _ _=>le_rfl) r' r' hr' (fun _=>le_rfl)
          (protected_restrict (hsub i) W' r' hp') (protected_restrict (hsub i) W' r' hp') hm' hm' t ht (S' i) hdiag hskew
      · by_cases h3 : straightPhysicalSectorKind i=3
        · simp only [h1,h2,h3,if_false,if_true]
          have hi : straightPhysicalActive i := by rw [straightPhysicalActive,h3];decide
          exact rootAny_loadedStraightPhysicalCoincident_zero_shape p i hi h3 W' hW' r' hr' t
        · simp only [h1,h2,h3,if_false]
          have hk : ∀ j : Fin 6,straightPhysicalSectorKind j=1∨straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
          rcases hk i with h|h|h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
  have hmid (i : Fin 6) (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : AnyPhysicalLoadValid (col i) T) :
      e i*(1+S i+T).det.re≤e' i*(1+S' i+anyRetainedAlignedOutside (straightPhysicalSectorKind i) T).det.re := by
    by_cases h1 : straightPhysicalSectorKind i=1
    · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inl h1))
      simpa [anyRetainedAlignedOutside,h1] using selected_straightPhysical_same_load_compare p i h1
        (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
        (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
    · by_cases h2 : straightPhysicalSectorKind i=2
      · have hncol : col i 0≠col i 1 := by
          intro h;rcases (hcol i).mp h with e|e <;> rw [h2] at e <;> contradiction
        obtain ⟨hdiag,hskew⟩:=anyPhysicalLoad_cross_skew (col i) _ hT hncol
        simpa [anyRetainedAlignedOutside,h2,alignedOppositePort] using selected_straightPhysical_cross_load_compare p i h2
          (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
          (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hdiag hskew
      · by_cases h3 : straightPhysicalSectorKind i=3
        · have hT' := anyPhysicalLoad_same_psd (col i) T hT ((hcol i).mpr (Or.inr h3))
          simpa [anyRetainedAlignedOutside,h3] using selected_straightPhysical_middle_load_compare p i h3
            (hgood i) (hsafe i) ψ hψ W W' hW hW' hn hle r r' hr hrle
            (protected_restrict (hsub i) W r hp) (protected_restrict (hsub i) W' r' hp') hm hm' t ht T hT'
        · have hk : ∀ j : Fin 6,straightPhysicalSectorKind j=1∨straightPhysicalSectorKind j=2∨straightPhysicalSectorKind j=3 := by decide +kernel
          rcases hk i with h|h|h
          · exact (h1 h).elim
          · exact (h2 h).elim
          · exact (h3 h).elim
  have H := straightPhysical_compare_all_loaded_conditional hAlign hC ψ hψ hgC hgP t ht e e' S S' hS hS'
    (fun i=>(he i).le) (fun i=>(he' i).le) (fun i=>(hdata' i).2.1)
    hv0.2.2.2.2.1 hv1.2.2.2.2.1 hv0.2.2.2.2.2.2.2 hv1.2.2.2.2.2.2.2
    (fun i hi=>⟨((hdata' i).2.2.2 hi).1,((hdata' i).2.2.2 hi).2.1⟩) hzero hmid
  have hprod (ϕ : Vertex→Vertex→ℝ) (hϕ : ∀ u v,ϕ v u= -ϕ u v)
      (A : Vertex→Vertex→ℝ) (hA : ∀ u v,A v u=A u v)
      (R : Vertex→ℝ) (hR : ∀ u,1≤R u) :
      ∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i ϕ A R t).det =
        ((∏ i : Fin 6,(rootAny_loadedStraightPhysicalD p i ϕ A R t).det.re : ℝ):ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro i _
    exact real_of_complex_nonneg _ (rootAny_loadedStraightPhysicalD_pos p i ϕ hϕ A hA R hR t).le
  rw [hprod ψ hψ W hW r hr,hprod θ₀ hθ₀ W' hW' r' hr']
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact H

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.BenzenoidOneInterior.Geometry.FluxHex
open Astra2.BenzenoidFourAdjacent Matrix
open scoped Matrix BigOperators
/-- Literal coefficient and phase inequality using only Mathlib types and
the true original physical ten-vertex retained matrix. -/
def straightPathScalarLiteral : Prop :=
  ∀ (v : Fin 17 → ℝ) (φ : Fin 6 → ℝ),
    (∀ i,0≤v i) →
    (∀ i, i≠0 → v i≤1) →
    (v 3≤1/2) →
    (v 14≤1/2) →
    ((v 3)^2≤v 1) →
    ((v 3)^2≤v 2) →
    ((v 7)^2≤v 5) →
    ((v 7)^2≤v 6) →
    ((v 10)^2≤v 8) →
    ((v 10)^2≤v 9) →
    ((v 14)^2≤v 12) →
    ((v 14)^2≤v 13) →
    v 1*v 2=v 15+(v 3)^2 →
    v 12*v 13=v 16+(v 14)^2 →
    let P (l : List (Fin 17)) := l.foldr (fun i r => v i*r) 1
    let A (θ : Fin 6 → ℝ) (l : List (Fin 6 × ℤ)) := l.foldr (fun (i,j) r => (j:ℝ)*θ i+r) 0
    let E (u : ℝ) : ℂ := Complex.exp ((u:ℂ)*Complex.I)
    let M (θ : Fin 6 → ℝ) : Matrix (Fin 10) (Fin 10) ℂ := !![(1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , 0 , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0;
Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) , 0 , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , 0;
0 , 0 , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ []));
Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , 0 , 0;
0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,1]:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,4]:ℝ):ℂ)*E (A θ []) , (1:ℂ)*((P [0,0,4]:ℝ):ℂ)*E (A θ [(1,1)]) , (-1:ℂ)*((P [0,0,3]:ℝ):ℂ)*E (A θ [(0,1)]) , 0 , 0 , 0;
0 , 0 , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , (1:ℂ)*((P [0,0,4]:ℝ):ℂ)*E (A θ [(1,-1)]) , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,4]:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,5]:ℝ):ℂ)*E (A θ []) , 0 , Complex.I*((-1:ℂ)*((P [0,0,7]:ℝ):ℂ)*E (A θ [(2,1)])) , 0 , 0;
0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , (-1:ℂ)*((P [0,0,3]:ℝ):ℂ)*E (A θ [(0,-1)]) , 0 , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,2]:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,8]:ℝ):ℂ)*E (A θ []) , 0 , Complex.I*((-1:ℂ)*((P [0,0,10]:ℝ):ℂ)*E (A θ [(3,1)])) , 0;
0 , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , Complex.I*((-1:ℂ)*((P [0,0,7]:ℝ):ℂ)*E (A θ [(2,-1)])) , 0 , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,6]:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,12]:ℝ):ℂ)*E (A θ []) , 0 , (-1:ℂ)*((P [0,0,14]:ℝ):ℂ)*E (A θ [(5,1)]);
Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , 0 , 0 , 0 , Complex.I*((-1:ℂ)*((P [0,0,10]:ℝ):ℂ)*E (A θ [(3,-1)])) , 0 , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,9]:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,11]:ℝ):ℂ)*E (A θ []) , (1:ℂ)*((P [0,0,11]:ℝ):ℂ)*E (A θ [(4,1)]);
0 , 0 , Complex.I*((1:ℂ)*((P [0]:ℝ):ℂ)*E (A θ [])) , 0 , 0 , 0 , 0 , (-1:ℂ)*((P [0,0,14]:ℝ):ℂ)*E (A θ [(5,-1)]) , (1:ℂ)*((P [0,0,11]:ℝ):ℂ)*E (A θ [(4,-1)]) , (1:ℂ)*((P []:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,11]:ℝ):ℂ)*E (A θ []) + (1:ℂ)*((P [0,0,13]:ℝ):ℂ)*E (A θ [])]
    (M φ).det.re≤(M 0).det.re

/-- This is exactly the proved normalized physical scalar claim, with
all endpoint PSD equations and individual coefficient bounds explicit. -/
theorem straightPathScalarLiteral_iff : straightPathScalarLiteral ↔ straightPhysicalScalarAlignClaim := by
  constructor
  · intro h d φ ha hb
    exact h d.v φ d.nonneg d.unitBound d.hs0 d.hs5 d.h0a d.h0b d.h2a d.h2b d.h3a d.h3b d.h5a d.h5b ha hb
  · intro h v φ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ha hb
    exact h ⟨v,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ φ ha hb

end Astra2.BenzenoidOneInterior.Geometry.FluxHex
end

section
namespace Astra2.ClosedFourPathLocalGlueStraightSplitV2
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy
open Astra2.BenzenoidOneInterior.Geometry.FluxHex
open TripleLattice

theorem actual_straight_local_glue_conditional : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro hs
  dsimp only
  intro H a b hB hC hsmaller
  change closedFullCluster H (straightNativePathCluster a b) at hC
  rw [←straightPhysicalCluster_native] at hC
  change GoodLoadedLiteral H
  obtain ⟨p,hpart⟩ := straightPhysical_actual_root_partition H hB a b hC
  have hgood (i : Fin 6) : GoodLoadedBody (p.part i) := by
    have hsub : p.part i⊆H := fun z hz=>(p.cover z).mpr ⟨i,hz⟩
    exact goodLoadedLiteral_to_original (hsmaller (p.part i) hsub (hpart i).2 (hpart i).1)
  exact goodLoadedLiteral_from_original (good_loaded_selected_straightPhysical_join_conditional
    (straightPathScalarLiteral_iff.mp (show straightPathScalarLiteral from hs)) a b hC p (fun i=>(hpart i).1) hgood)
end Astra2.ClosedFourPathLocalGlueStraightSplitV2
end

/-- The exact literal child of the independently supported scalar/physical closed-path decomposition. -/
theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := Astra2.ClosedFourPathLocalGlueStraightSplitV2.actual_straight_local_glue_conditional

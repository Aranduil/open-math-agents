import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H1.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R3.H4.R1.H3.R1.H4.R1.H1
-- Credit: @William7743

/-!
# Ordered fundamental groups and the two marked coordinates

This is a conditional reduction of H1 in #403372. The ordered
existence and intersection statements H1 and H2 below remain open.

For d at least two the new H1 concerns only the ordered subvariety.
The coordinate map on fundamental groups is required to be injective
with image the tuples whose product has finite order in the
abelianization. This is the kernel predicted by the sum to the
Albanese lattice. Each pair of coordinates must coincide somewhere.
There is no assumption about the topology of an orbit space in H1.

Here is how the ordered condition yields finiteness downstairs.
At a point fixed by (i j) lift a tuple with entries a at i and its
inverse at a third mark. Subtract its transpose in the group by
multiplying by the inverse. This gives a move between i and j in
the kernel of projection. Transport back changes each entry by a
possibly different inner automorphism. The two entries still cancel
in the abelianization. Two moves using distinct auxiliary marks give
an arbitrary commutator in a single coordinate. Eliminating all but
one mark therefore leaves at most the torsion of the abelianization.

We prove path lifting directly for open and closed surjections with
finite fibres from a regular Hausdorff space. The lifted endpoints
can be joined without changing the projected loop class by using
paths through the fixed points of transpositions. Charts and a
finite cover argument supply finite generation for the original
fundamental group. Partial traces recover the ordered points from
the Segre coordinates and hence give path connectedness upstairs.

The ordered intersection identity has separate equal and distinct
mark terms. Summing gives the coefficient t+1 after normalization.
In dimension one H2 asks only for the total of the one-coordinate
pushforwards and a simply connected orbit space, as suggested by a
pencil. A closed cochain of degree zero has constant vertex values.
Both orders of the face pairing therefore reduce to one mark.
For d = 0 a single point with coefficient 1/r suffices.

Original statement by @Hennyrick, earlier reductions by @zxcipo753,
@Falcury and @William7743. The projector, compactness, singleton and
partial trace arguments adapt @William7743's #327251, #398122,
#405936 and proofs of R2.H1.R2.H2.R1.H1 and
R3.H2.R1.H3.R1.H2.R1.H2, including the contributions credited there.
The ordered slice and mark identities follow the proposal of
@William7743 in #403372. For background on symmetric products see
Bogomolov, Cascini and de Oliveira, Singularities on complete
algebraic varieties, sections 3 and 4. Released under Apache 2.0.
-/

noncomputable section
open OMA.S_wp_hodge_conjecture Set Finsupp Module
open scoped Classical BigOperators Topology

namespace Marked38

open Abelianization (of)

lemma other_slot {r : ℕ} (hr : 3 ≤ r) (i j : Fin r) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  by_contra! h
  have f : (Finset.univ : Finset (Fin r)) ⊆ {i,j} := by
    intro k _
    by_cases ki : k = i
    · simp [ki]
    · simp [h k ki]
  have h1 := Finset.card_le_card f
  have h2 := Finset.card_insert_le i ({j} : Finset (Fin r))
  rw [Finset.card_univ,Fintype.card_fin] at h1
  rw [Finset.card_singleton] at h2
  omega

section
variable {G H P : Type} [Group G] [Group H] [Group P] {r : ℕ}

lemma total_single (i : Fin r) (a : G) : (∏ j, of ((Pi.mulSingle i a : Fin r → G) j)) = of a := by
  rw [Fintype.prod_eq_single i]
  · rw [Pi.mulSingle_eq_same]
  · intro j hj
    rw [Pi.mulSingle_eq_of_ne hj,map_one]

lemma total_mul (v w : Fin r → G) :
    (∏ i, of ((v*w) i)) = (∏ i, of (v i)) * (∏ i, of (w i)) := by
  simp only [Pi.mul_apply,map_mul,Finset.prod_mul_distrib]

/- A subgroup containing all paired moves up to a conjugation at
the second slot contains the entire kernel of the total abelian class. -/
set_option maxHeartbeats 1200000 in
lemma moves {L : Subgroup (Fin r → G)} (hr : 3 ≤ r)
    (move : ∀ i j, i ≠ j → ∀ a : G, ∃ b : G, of b = of a ∧
       (Pi.mulSingle i a : Fin r → G) * Pi.mulSingle j b⁻¹ ∈ L)
    (w : Fin r → G) (zero : (∏ i, of (w i)) = 1) : w ∈ L := by
  have comm (i : Fin r) (a : G) (ha : of a = 1) : (Pi.mulSingle i a : Fin r → G) ∈ L := by
    have sub : commutator G ≤ L.comap (MonoidHom.mulSingle (fun _ : Fin r => G) i) := by
      rw [commutator_eq_closure,Subgroup.closure_le]
      rintro _ ⟨p,q,rfl⟩
      obtain ⟨j,ji,_⟩ := other_slot hr i i
      obtain ⟨k,ki,kj⟩ := other_slot hr i j
      obtain ⟨b,_,hb⟩ := move i j ji.symm p
      obtain ⟨c,_,hc⟩ := move i k ki.symm q
      have hh := L.mul_mem (L.mul_mem (L.mul_mem hb hc) (L.inv_mem hb)) (L.inv_mem hc)
      change (Pi.mulSingle i (p*q*p⁻¹*q⁻¹) : Fin r → G) ∈ L
      convert hh using 1
      funext l
      by_cases h : l = i
      · subst l
        simp [Pi.mulSingle_apply,ji.symm,ki.symm]
      by_cases h' : l = j
      · subst l
        simp [Pi.mulSingle_apply,ji,kj.symm]
      simp [Pi.mulSingle_apply,h,h']
    apply sub
    rw [← Abelianization.ker_of]
    exact ha
  let p : Fin r := ⟨0,by omega⟩
  have adjust (s : Finset (Fin r)) : ∃ v ∈ L, (∏ i, of (v i)) = 1 ∧
      ∀ i ∈ s, i ≠ p → v i = w i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,L.one_mem,by simp,by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v,hv,ev,h⟩ := ih
      by_cases ip : i = p
      · subst i
        exact ⟨v,hv,ev,fun j hj jp => h j ((Finset.mem_insert.mp hj).resolve_left jp) jp⟩
      obtain ⟨b,hb,m⟩ := move i p ip ((v i)⁻¹ * w i)
      refine ⟨_, L.mul_mem hv m,?_,?_⟩
      · rw [total_mul,total_mul,total_single,total_single,ev,map_inv,hb,one_mul,mul_inv_cancel]
      · intro j hj jp
        rcases Finset.mem_insert.mp hj with rfl | js
        · simp [Pi.mulSingle_apply,jp]
        have ji : j ≠ i := by rintro rfl; contradiction
        simp [Pi.mulSingle_apply,ji,jp,h j js jp]
  obtain ⟨v,hv,ev,h⟩ := adjust Finset.univ
  have single : w * v⁻¹ = Pi.mulSingle p (w p * (v p)⁻¹) := by
    funext j
    by_cases jp : j = p
    · subst j; simp
    simp [Pi.mulSingle_apply,jp,h j (Finset.mem_univ j) jp]
  have g : of (w p * (v p)⁻¹) = 1 := by
    rw [← total_single p,← single,total_mul,zero]
    simp only [Pi.inv_apply,map_inv,Finset.prod_inv_distrib,ev,inv_one,one_mul]
  have hm := comm p _ g
  rw [← single] at hm
  simpa using L.mul_mem hm hv

lemma finite_via_moves (hr : 3 ≤ r) (f : P →* (Fin r → G))
    (inj : Function.Injective f) (tor : ∀ x, IsOfFinOrder (∏ i, of (f x i)))
    (fin : Finite {a : Abelianization G // IsOfFinOrder a})
    (q : P →* H) (sur : Function.Surjective q)
    (mv : ∀ i j, i ≠ j → ∀ a : G, ∃ b : G, of b = of a ∧
        ∃ x, q x = 1 ∧ f x = (Pi.mulSingle i a : Fin r → G) * Pi.mulSingle j b⁻¹) :
    Finite H := by
  let L := q.ker.map f
  have eq (x y) (h : (∏ i, of (f x i)) = ∏ i, of (f y i)) : q x = q y := by
    have hf : f (x*y⁻¹) ∈ L := by
      apply moves hr
      · intro i j ij a
        obtain ⟨b,hb,z,hz,e⟩ := mv i j ij a
        exact ⟨b,hb,z,hz,e⟩
      rw [map_mul,map_inv,total_mul]
      simp only [Pi.inv_apply,map_inv,Finset.prod_inv_distrib,h,mul_inv_cancel]
    obtain ⟨z,hz,e⟩ := hf
    have hq : q (x*y⁻¹) = 1 := (inj e) ▸ (show q z = 1 from hz)
    rwa [map_mul,map_inv,mul_inv_eq_one] at hq
  choose s hs using sur
  let u : H → {a : Abelianization G // IsOfFinOrder a} := fun x => ⟨_,tor (s x)⟩
  apply Finite.of_injective u
  intro x y h
  exact (hs x).symm.trans ((eq _ _ (congrArg Subtype.val h)).trans (hs y))
end

section
variable {P G H : Type} [Group P] [Group G] [Group H] {r : ℕ}

lemma swap_move (hr : 3 ≤ r) (f : P →* (Fin r → G)) (q : P →* H)
    (lift : ∀ x, (∏ i, of (x i)) = 1 → x ∈ range f)
    {i j : Fin r} (ij : i ≠ j)
    (T : P →* P) (tag : ∀ x l, f (T x) l = f x (Equiv.swap i j l))
    (same : ∀ x, q (T x) = q x) (a : G) :
    ∃ z, q z = 1 ∧ f z = (Pi.mulSingle i a : Fin r → G) * Pi.mulSingle j a⁻¹ := by
  obtain ⟨k,ki,kj⟩ := other_slot hr i j
  obtain ⟨x,hx⟩ := lift ((Pi.mulSingle i a : Fin r → G) * Pi.mulSingle k a⁻¹)
    (by rw [total_mul,total_single,total_single,map_inv,mul_inv_cancel])
  refine ⟨x*(T x)⁻¹, by rw [map_mul,map_inv,same,mul_inv_cancel],?_⟩
  funext l
  rw [map_mul,map_inv,Pi.mul_apply,Pi.inv_apply,tag,hx]
  by_cases li : l = i
  · subst l
    simp [Pi.mulSingle_apply,ij,ij.symm,ki.symm,kj.symm]
  by_cases lj : l = j
  · subst l
    simp [Pi.mulSingle_apply,ij,ij.symm,ki.symm,kj.symm]
  rw [Equiv.swap_apply_of_ne_of_ne li lj]
  simp [Pi.mulSingle_apply,li,lj]

end

open FundamentalGroup
open Path.Homotopic.Quotient

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {a b c : X} {o : Y}

lemma transport_eq (u : Path a b) (x : FundamentalGroup X a) :
    (fundamentalGroupMulEquivOfPath u x).toPath =
      (mk u).symm.trans (x.toPath.trans (mk u)) := by rfl

lemma map_join (f : C(X,Y)) (u : Path.Homotopic.Quotient a b) (v : Path.Homotopic.Quotient b c) :
    (u.trans v).map f = (u.map f).trans (v.map f) :=
  (FundamentalGroupoid.map f).map_comp (X := FundamentalGroupoid.mk a)
    (Y := FundamentalGroupoid.mk b) (Z := FundamentalGroupoid.mk c) u v

lemma map_back (f : C(X,Y)) (u : Path.Homotopic.Quotient a b) :
    u.symm.map f = (u.map f).symm := by
  obtain ⟨v,rfl⟩ := mk_surjective u
  rfl

lemma swap_square (T : C(X,X)) (h : T a = a) (f g : C(X,Y)) (e : f.comp T = g)
    (L : ∀ y:Y, Path y o) (x : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath (L (f a)) (FundamentalGroup.map f a (mapOfEq T h x)) =
      fundamentalGroupMulEquivOfPath (L (g a)) (FundamentalGroup.map g a x) := by
  subst g
  have compat (b) (e : b = a) (x : FundamentalGroup X b) :
      fundamentalGroupMulEquivOfPath (L (f a))
        (FundamentalGroup.map f a (fromPath (x.toPath.cast e.symm e.symm))) =
      fundamentalGroupMulEquivOfPath (L (f b)) (FundamentalGroup.map f b x) := by
    subst b
    rw [cast_rfl_rfl]
  rw [mapOfEq_apply]
  refine (compat _ h (FundamentalGroup.map T a x)).trans ?_
  apply congrArg (fundamentalGroupMulEquivOfPath (L (f (T a))))
  exact (Path.Homotopic.Quotient.map_comp (p := x.toPath) (f := T) (g := f)).symm
lemma map_change (f : C(X,Y)) (u : Path a b) (x : FundamentalGroup X a) :
    FundamentalGroup.map f b (fundamentalGroupMulEquivOfPath u x) =
    fundamentalGroupMulEquivOfPath (u.map f.continuous) (FundamentalGroup.map f a x) := by
  change ((mk u).symm.trans (x.toPath.trans (mk u))).map f =
    (mk (u.map f.continuous)).symm.trans ((x.toPath.map f).trans (mk (u.map f.continuous)))
  rw [map_join,map_join,map_back,mk_map]

lemma compose_change (u : Path a b) (v : Path b c) (x : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath v (fundamentalGroupMulEquivOfPath u x) =
      fundamentalGroupMulEquivOfPath (u.trans v) x := by
  have rev : (mk (u.trans v)).symm = (mk v).symm.trans (mk u).symm := by
    rw [← mk_symm,← mk_symm,← mk_symm,← mk_trans,Path.trans_symm]
  change (mk v).symm.trans (((mk u).symm.trans (x.toPath.trans (mk u))).trans (mk v)) =
    (mk (u.trans v)).symm.trans (x.toPath.trans (mk (u.trans v)))
  rw [rev,mk_trans]
  simp only [trans_assoc]

lemma mark_change (f : C(X,Y)) (L : ∀ y:Y, Path y o) (u : Path a b) :
    ∃ Cg : FundamentalGroup Y o ≃* FundamentalGroup Y o,
      (∀ g, of (Cg g) = of g) ∧
      ∀ x : FundamentalGroup X a,
        fundamentalGroupMulEquivOfPath (L (f b))
          (FundamentalGroup.map f b (fundamentalGroupMulEquivOfPath u x)) =
        Cg (fundamentalGroupMulEquivOfPath (L (f a)) (FundamentalGroup.map f a x)) := by
  let w := (L (f a)).symm.trans ((u.map f.continuous).trans (L (f b)))
  refine ⟨fundamentalGroupMulEquivOfPath w,?_,?_⟩
  · intro g
    let k : FundamentalGroup Y o := fromPath (mk w)
    change of (k*g*k⁻¹) = of g
    rw [map_mul,map_mul,map_inv,mul_right_comm,mul_inv_cancel,one_mul]
  intro x
  rw [map_change,compose_change,compose_change]
  have h : mk ((L (f a)).trans w) = mk ((u.map f.continuous).trans (L (f b))) := by
    simp only [w,mk_trans,mk_symm,← trans_assoc,trans_symm,refl_trans]
  change (mk ((u.map f.continuous).trans (L (f b)))).symm.trans ((FundamentalGroup.map f a x).toPath.trans (mk ((u.map f.continuous).trans (L (f b))))) =
    (mk ((L (f a)).trans w)).symm.trans ((FundamentalGroup.map f a x).toPath.trans (mk ((L (f a)).trans w)))
  rw [h]

end

section
variable {S X Q : Type} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Q] {r : ℕ}

set_option maxHeartbeats 1400000 in
theorem orbit_finite (hr : 3 ≤ r) (c : Fin r → C(S,X)) (o : X)
    (L : ∀ x : X, Path x o)
    (fin : Finite {a : Abelianization (FundamentalGroup X o) // IsOfFinOrder a})
    [PathConnectedSpace S]
    (q : C(S,Q)) (sur : ∀ x : S, Function.Surjective (FundamentalGroup.map q x))
    (move : ∀ i j : Fin r, i ≠ j → ∃ (y : S) (T : C(S,S)), T y = y ∧ q.comp T = q ∧
      ∀ l, (c l).comp T = c (Equiv.swap i j l))
    (fib : ∀ b : S,
      let f := fun x : FundamentalGroup S b => fun i =>
        fundamentalGroupMulEquivOfPath (L (c i b)) (FundamentalGroup.map (c i) b x)
      Function.Injective f ∧ ∀ x, x ∈ range f ↔ IsOfFinOrder (∏ i, of (x i)))
    (b : S) : Finite (FundamentalGroup Q (q b)) := by
  let G := FundamentalGroup X o
  let F (x : S) : FundamentalGroup S x →* (Fin r → G) :=
    MonoidHom.pi (fun i => (fundamentalGroupMulEquivOfPath (L (c i x))).toMonoidHom.comp
      (FundamentalGroup.map (c i) x))
  refine finite_via_moves hr (F b) (fib b).1 (fun x => ((fib b).2 (F b x)).mp ⟨x,rfl⟩) fin
    (FundamentalGroup.map q b) (sur b) ?_
  intro i j ij a
  obtain ⟨y,T,ty,qt,ct⟩ := move i j ij
  let u := PathConnectedSpace.somePath y b
  choose Cg hab eff using fun k => mark_change (c k) L u
  have inv (x : FundamentalGroup S y) :
      FundamentalGroup.map q y (mapOfEq T ty x) = FundamentalGroup.map q y x := by
    have compat (b' : S) (e : b' = y) (w : FundamentalGroup S b') :
        FundamentalGroup.map q y (fromPath (w.toPath.cast e.symm e.symm)) =
          fromPath ((w.toPath.map q).cast (congrArg q e.symm) (congrArg q e.symm)) := by
      subst b'
      simp only [cast_rfl_rfl]
      rfl
    rw [mapOfEq_apply]
    refine (compat _ ty (FundamentalGroup.map T y x)).trans ?_
    have fixed (f : C(S,Q)) (e : f = q) (p : q y = f y) :
        (x.toPath.map f).cast p p = x.toPath.map q := by
      subst f; exact cast_rfl_rfl _
    change ((x.toPath.map T).map q).cast _ _ = x.toPath.map q
    rw [← Path.Homotopic.Quotient.map_comp]
    exact fixed _ qt _
  have ret (x : FundamentalGroup S y) (k) : F y (mapOfEq T ty x) k = F y x (Equiv.swap i j k) :=
    swap_square T ty _ _ (ct k) L x
  let a' := (Cg i).symm a
  obtain ⟨z,hz,ez⟩ := swap_move hr (F y) (FundamentalGroup.map q y)
    (fun t e => ((fib y).2 t).mpr (by rw [e]; exact IsOfFinOrder.one)) ij (mapOfEq T ty)
      ret inv a'
  have ai : Cg i a' = a := (Cg i).apply_symm_apply a
  refine ⟨Cg j a',(hab j a').trans (by rw [← hab i a',ai]),fundamentalGroupMulEquivOfPath u z,?_,?_⟩
  · rw [map_change,hz,map_one]
  funext k
  have e : F b (fundamentalGroupMulEquivOfPath u z) k = Cg k (F y z k) := eff k z
  rw [e,ez]
  by_cases ki : k = i
  · subst k; simp [Pi.mulSingle_apply,ij,ai]
  by_cases kj : k = j
  · subst k; simp [Pi.mulSingle_apply,ij.symm]
  simp [Pi.mulSingle_apply,ki,kj]
  rfl
end

open scoped unitInterval

section
variable {S Q : Type} [TopologicalSpace S] [T3Space S] [TopologicalSpace Q]

/- A continuous open and closed map with finite fibres lifts paths.
On finite meshes, require endpoints to stay together whenever a
relatively clopen set separates the inverse image of a subinterval.
Compactness of the product of the fibres gives a simultaneous choice. -/
set_option maxHeartbeats 2300000 in
theorem lift_interval (q : C(S,Q)) (op : IsOpenMap q) (cl : IsClosedMap q)
    (onto : Function.Surjective q) (fin : ∀ y, (q ⁻¹' {y}).Finite)
    (a : C(I,Q)) :
    ∃ f : C(I,S), ∀ t, q (f t) = a t := by
  let B := fun t => {x : S // q x = a t}
  have small (t) : Finite (B t) := (fin (a t)).to_subtype
  letI : ∀ t, Finite (B t) := small
  letI : ∀ t, Nonempty (B t) := fun t => ⟨⟨(onto (a t)).choose,(onto (a t)).choose_spec⟩⟩
  let R := fun (t u : I) (x : B t) (y : B u) =>
    ∀ U C : Set S, IsOpen U → IsClosed C →
    (∀ v ∈ Icc t u, ∀ z, q z = a v → (z ∈ U ↔ z ∈ C)) → x.val ∈ U → y.val ∈ U
  have self (t) (x : B t) : R t t x x := fun _ _ _ _ _ h => h
  have comp {t u v} (tu : t ≤ u) (uv : u ≤ v)
      {x : B t} {y : B u} {z : B v} (h : R t u x y) (g : R u v y z) : R t v x z := by
    intro U C o c e hx
    apply g U C o c (fun w hw => e w ⟨tu.trans hw.1,hw.2⟩)
    exact h U C o c (fun w hw => e w ⟨hw.1,hw.2.trans uv⟩) hx
  have advance {t u} (tu : t ≤ u) (x : B t) : ∃ y : B u, R t u x y := by
    by_contra bad
    have fail (y : B u) : ∃ U C : Set S, IsOpen U ∧ IsClosed C ∧
        (∀ v ∈ Icc t u, ∀ z, q z = a v → (z ∈ U ↔ z ∈ C)) ∧ x.val ∈ U ∧ y.val ∉ U := by
      have h : ¬R t u x y := fun h => bad ⟨_,h⟩
      unfold R at h
      push Not at h
      exact h
    choose U C o c e xx yy using fail
    let V := ⋂ y, U y
    let K := ⋂ y, C y
    have ov : IsOpen V := isOpen_iInter_of_finite o
    have ck : IsClosed K := isClosed_iInter c
    have eq (v) (hv : v ∈ Icc t u) (z) (hz : q z = a v) : z ∈ V ↔ z ∈ K := by
      simp only [V,K,mem_iInter]
      exact forall_congr' (fun y => e y v hv z hz)
    let D := a ⁻¹' (q '' V)
    let E := a ⁻¹' (q '' K)
    have od : IsOpen D := (op _ ov).preimage a.continuous
    have ce : IsClosed E := (cl _ ck).preimage a.continuous
    have de (v) (hv : v ∈ Icc t u) : v ∈ D ↔ v ∈ E := by
      constructor
      · rintro ⟨z,hz,h⟩
        exact ⟨z,(eq v hv _ h).mp hz,h⟩
      · rintro ⟨z,hz,h⟩
        exact ⟨z,(eq v hv _ h).mpr hz,h⟩
    have dt : t ∈ D := ⟨x.val,mem_iInter.mpr xx,x.property⟩
    have ne : u ∈ Eᶜ := by
      intro hu
      obtain ⟨z,hz,h⟩ := (de u ⟨tu,le_rfl⟩).mpr hu
      exact yy ⟨z,h⟩ (mem_iInter.mp hz ⟨z,h⟩)
    have sub : Icc t u ⊆ D ∪ Eᶜ := by
      intro v hv
      by_cases h : v ∈ E
      · exact Or.inl ((de _ hv).mpr h)
      exact Or.inr h
    obtain ⟨v,hv,hd,he⟩ := isPreconnected_Icc D Eᶜ od ce.isOpen_compl sub
      ⟨t,⟨le_rfl,tu⟩,dt⟩ ⟨u,⟨tu,le_rfl⟩,ne⟩
    exact he ((de v hv).mp hd)

  let allowed := fun s : Finset I => {f : (∀ t, B t) | ∀ t ∈ s, ∀ u ∈ s, t ≤ u → R t u (f t) (f u)}
  have mesh (s : Finset I) : (allowed s).Nonempty := by
    induction s using Finset.induction_on_max with
    | empty => exact ⟨fun t => Classical.arbitrary (B t),by simp [allowed]⟩
    | insert v s lt ih =>
      obtain ⟨f,hf⟩ := ih
      have last : ∃ z : B v, ∀ t ∈ s, R t v (f t) z := by
        by_cases hs : s.Nonempty
        · let u := s.max' hs
          have hu : u ∈ s := s.max'_mem hs
          have uv := (lt _ hu).le
          obtain ⟨z,hz⟩ := advance uv (f u)
          refine ⟨z,fun t ht => ?_⟩
          have tu : t ≤ u := s.le_max' _ ht
          exact comp tu uv (hf t ht u hu tu) hz
        exact ⟨f v,fun t ht => (hs ⟨t,ht⟩).elim⟩
      obtain ⟨z,hz⟩ := last
      refine ⟨Function.update f v z,?_⟩
      intro t ht u hu tu
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · rcases Finset.mem_insert.mp hu with rfl | hu
        · exact self _ _
        exact ((lt u hu).not_ge tu).elim
      rcases Finset.mem_insert.mp hu with rfl | hu
      · rw [Function.update_self,Function.update_of_ne (lt _ ht').ne]
        exact hz _ ht'
      rw [Function.update_of_ne (lt _ ht').ne,Function.update_of_ne (lt _ hu).ne]
      exact hf _ ht' _ hu tu
  have cc (s : Finset I) : IsClosed (allowed s) := by
    have eq : allowed s = ⋂ t ∈ s, ⋂ u ∈ s, ⋂ _ : t ≤ u, {f : (∀ t, B t) | R t u (f t) (f u)} := by
      ext f
      simp only [allowed,mem_setOf,mem_iInter]
    rw [eq]
    refine isClosed_iInter (fun t => isClosed_iInter fun _ => isClosed_iInter fun u =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => ?_)
    let K := {z : B t × B u | R t u z.1 z.2}
    have k : IsClosed K := (Set.toFinite K).isClosed
    exact k.preimage ((continuous_apply t).prodMk (continuous_apply u))
  have di : Directed (· ⊇ ·) allowed := by
    intro s t
    exact ⟨s ∪ t,fun f h i hi j hj => h i (Finset.mem_union_left _ hi) j
      (Finset.mem_union_left _ hj), fun f h i hi j hj => h i (Finset.mem_union_right _ hi) j
      (Finset.mem_union_right _ hj)⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    allowed di mesh (fun s => (cc s).isCompact) cc
  have rel (t u) (h : t ≤ u) : R t u (f t) (f u) :=
    mem_iInter.mp hf ({t,u} : Finset I) t (by simp) u (by simp) h

  let g : I → S := fun t => (f t).val
  refine ⟨⟨g,?_⟩,fun t => (f t).property⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_def.mpr
  intro O hO
  have rm : IsClosed ((q ⁻¹' {a t}) \ {g t}) := ((fin (a t)).diff (t := {g t})).isClosed
  have n : ((q ⁻¹' {a t}) \ {g t})ᶜ ∈ 𝓝 (g t) :=
    rm.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  obtain ⟨K,nk,ck,sub⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem hO n)
  have ik : g t ∈ interior K := mem_interior_iff_mem_nhds.mpr nk
  let W := K \ interior K
  have cw : IsClosed W := ck.inter isOpen_interior.isClosed_compl
  have nt : a t ∉ q '' W := by
    rintro ⟨x,⟨hx,h⟩,he⟩
    have ne : x ≠ g t := fun e => h (e.symm ▸ ik)
    exact (sub hx).2 ⟨he,ne⟩
  have good := ((cl _ cw).isOpen_compl.preimage a.continuous).mem_nhds (show t ∈ a ⁻¹' (q '' W)ᶜ from nt)
  obtain ⟨ε,hε,hd⟩ := Metric.mem_nhds_iff.mp good
  let D := Metric.ball t ε
  have nd : D ∈ 𝓝 t := Metric.ball_mem_nhds t hε
  have ord : D.OrdConnected := by
    constructor
    intro x hx y hy z hz
    have h1 : (x : ℝ) ≤ (z : ℝ) := hz.1
    have h2 : (z : ℝ) ≤ (y : ℝ) := hz.2
    simp only [D,Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt] at hx hy ⊢
    constructor <;> linarith
  refine Filter.mem_of_superset nd ?_
  intro u hu
  have eq (v) (hv : v ∈ D) (z) (hz : q z = a v) : z ∈ interior K ↔ z ∈ K :=
    ⟨fun i => interior_subset i, fun k => by
      by_contra j
      exact hd hv ⟨z,⟨k,j⟩,hz⟩⟩
  have ht := mem_of_mem_nhds nd
  apply fun h : g u ∈ K => (sub h).1
  rcases le_total t u with l|l
  · exact interior_subset (rel _ _ l _ _ isOpen_interior ck
      (fun v hv => eq v (ord.out ht hu hv)) ik)
  by_contra no
  exact rel _ _ l Kᶜ (interior K)ᶜ ck.isOpen_compl isOpen_interior.isClosed_compl
    (fun v hv z hz => not_congr (eq v (ord.out hu ht hv) z hz).symm) no (interior_subset ik)
end

section
open scoped unitInterval
variable {S Q : Type} [TopologicalSpace S] [T3Space S] [TopologicalSpace Q] {r : ℕ}

lemma qmap_swap (q : C(S,Q)) (T : C(S,S)) (qt : q.comp T = q) (x y : S) (ty : T y = y)
    [PathConnectedSpace S] :
    ∃ h : q x = q (T x), ∃ w : Path.Homotopic.Quotient x (T x),
      w.map q = (Path.Homotopic.Quotient.refl (q x)).cast rfl h.symm := by
  let u := PathConnectedSpace.somePath x y
  let v : Path (T x) y := (u.map T.continuous).cast rfl ty.symm
  have h : q x = q (T x) := (DFunLike.congr_fun qt x).symm
  refine ⟨h,(mk u).trans (mk v).symm,?_⟩
  have same : HEq ((mk u).map q) ((mk v).map q) :=
    Path.Homotopic.hpath_hext (p₁ := u.map q.continuous) (p₂ := v.map q.continuous)
      (fun t => (DFunLike.congr_fun qt (u t)).symm)
  have rule {b c d : Q} (h : b = c) (p : Path.Homotopic.Quotient b d)
      (s : Path.Homotopic.Quotient c d) (e : HEq p s) :
      p.trans s.symm = (Path.Homotopic.Quotient.refl b).cast rfl h.symm := by
    subst c
    rw [eq_of_heq e,trans_symm,cast_rfl_rfl]
  rw [map_join,map_back]
  exact rule h _ _ same

lemma orbit_surj (q : C(S,Q)) (op : IsOpenMap q) (cl : IsClosedMap q)
    (onto : Function.Surjective q) (fin : ∀ y, (q ⁻¹' {y}).Finite)
    (act : Equiv.Perm (Fin r) → C(S,S)) (neutral : ∀ x, act 1 x = x)
    (right : ∀ ρ τ x, act (ρ*τ) x = act τ (act ρ x))
    (orbit : ∀ x y, q x = q y ↔ ∃ ρ, y = act ρ x)
    (fixed : ∀ i j, ∃ x, act (Equiv.swap i j) x = x)
    [PathConnectedSpace S] (b : S) : Function.Surjective (FundamentalGroup.map q b) := by
  let R := fun x y : S => ∃ h : q x = q y, ∃ w : Path.Homotopic.Quotient x y,
    w.map q = (Path.Homotopic.Quotient.refl (q x)).cast rfl h.symm
  have join {x y z} (u : R x y) (v : R y z) : R x z := by
    obtain ⟨e,p,hp⟩ := u
    obtain ⟨f,s,hs⟩ := v
    refine ⟨e.trans f,p.trans s,?_⟩
    rw [map_join,hp,hs]
    have rule {i j k : Q} (e : i = j) (f : j = k) :
        ((Path.Homotopic.Quotient.refl i).cast rfl e.symm).trans
          ((Path.Homotopic.Quotient.refl j).cast rfl f.symm) =
        (Path.Homotopic.Quotient.refl i).cast rfl (e.trans f).symm := by
      subst j k; simp only [cast_rfl_rfl,trans_refl]
    exact rule e f

  have all (x y : S) (e : q x = q y) : R x y := by
    obtain ⟨ρ,rfl⟩ := (orbit x y).mp e
    clear e
    induction ρ using Equiv.Perm.swap_induction_on' with
    | one =>
      rw [neutral]
      exact ⟨rfl,Path.Homotopic.Quotient.refl x,by rw [cast_rfl_rfl]; rfl⟩
    | mul_swap ρ i j ij ih =>
      rw [right]
      obtain ⟨z,hz⟩ := fixed i j
      have same : q.comp (act (Equiv.swap i j)) = q := by
        apply ContinuousMap.ext
        intro w
        exact ((orbit w _).mpr ⟨_,rfl⟩).symm
      exact join ih (qmap_swap q _ same _ z hz)
  intro w
  obtain ⟨α,hα⟩ := mk_surjective w.toPath
  obtain ⟨f,hf⟩ := lift_interval q op cl onto fin α.toContinuousMap
  have px : q (f 0) = q b := (hf 0).trans α.source
  have py : q (f 1) = q b := (hf 1).trans α.target
  obtain ⟨ex,l,hl⟩ := all b (f 0) px.symm
  obtain ⟨ey,u,hu⟩ := all (f 1) b py
  let β : Path (f 0) (f 1) := ⟨f,rfl,rfl⟩
  have e : HEq ((mk β).map q) (mk α) :=
    Path.Homotopic.hpath_hext (p₁ := β.map q.continuous) (p₂ := α) hf
  have rule {a x y : Q} (ex : a = x) (ey : y = a)
      (v : Path.Homotopic.Quotient x y) (g : Path.Homotopic.Quotient a a)
      (e : HEq v g) :
      ((Path.Homotopic.Quotient.refl a).cast rfl ex.symm).trans
        (v.trans ((Path.Homotopic.Quotient.refl y).cast rfl ey.symm)) = g := by
    subst x y
    rw [eq_of_heq e,cast_rfl_rfl,trans_refl,refl_trans]
  refine ⟨fromPath (l.trans ((mk β).trans u)),?_⟩
  change (l.trans ((mk β).trans u)).map q = w.toPath
  rw [map_join,map_join,hl,hu,← hα]
  exact rule ex ey _ _ e
end

section
variable {n r : ℕ} {X : Set (HSpace n)} {S : Set (Fin r → HSpace n)}

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 2048 in
theorem marked_quotient (hr : 3 ≤ r) [PathConnectedSpace ↥X] [PathConnectedSpace ↥S]
    (fin : ∀ o : ↥X, Finite {a : Abelianization (FundamentalGroup ↥X o) // IsOfFinOrder a})
    (h : ∀ x ∈ S, ∀ i, x i ∈ X)
    (stab : ∀ x ∈ S, ∀ ρ : Equiv.Perm (Fin r), x ∘ ρ ∈ S)
    (meet : ∀ i j, ∃ x ∈ S, x i = x j)
    (fib : ∀ (b : ↥S) (o : ↥X) (u : ∀ i, Path (⟨b.val i,h _ b.property i⟩ : ↥X) o),
      let G := FundamentalGroup ↥X o
      let f := fun x : FundamentalGroup ↥S b => fun i =>
        fundamentalGroupMulEquivOfPath (u i)
          (FundamentalGroup.map (⟨fun z : ↥S => ⟨z.val i,h _ z.property i⟩,
            ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩ : C(↥S,↥X)) b x)
      Function.Injective f ∧ ∀ x : Fin r → G, x ∈ range f ↔ IsOfFinOrder (∏ i,of (x i))) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (p : ↥S → Q), Topology.IsQuotientMap p ∧
      (∀ x y, p x=p y ↔ ∃ ρ : Equiv.Perm (Fin r), y.val=x.val ∘ ρ) ∧
      ∀ b, Finite (FundamentalGroup Q b) := by
  let act := fun ρ : Equiv.Perm (Fin r) =>
    (⟨fun x : ↥S => ⟨x.val ∘ ρ,stab _ x.property ρ⟩,
      by apply Continuous.subtype_mk; apply continuous_pi; intro i; exact (continuous_apply (ρ i)).comp continuous_subtype_val⟩ :
      C(↥S,↥S))
  have emp (x) : act 1 x = x := rfl
  have mul (ρ τ x) : act (ρ*τ) x = act τ (act ρ x) := rfl
  let rel : Setoid (↥S) := {
    r := fun x y => ∃ ρ, y = act ρ x
    iseqv := by
      constructor
      · exact fun x => ⟨1,(emp x).symm⟩
      · rintro x _ ⟨ρ,rfl⟩
        exact ⟨ρ⁻¹, by rw [← mul,mul_inv_cancel,emp]⟩
      · rintro x _ _ ⟨ρ,rfl⟩ ⟨τ,rfl⟩
        exact ⟨ρ*τ,rfl⟩ }
  let Q := Quotient rel
  letI : TopologicalSpace Q := inferInstanceAs (TopologicalSpace (Quotient rel))
  have hq : Topology.IsQuotientMap (@Quotient.mk' _ rel) := isQuotientMap_quotient_mk'
  let p : C(↥S,Q) := ⟨_,hq.continuous⟩
  have eq (x y) : p x = p y ↔ ∃ ρ, y = act ρ x := Quotient.eq
  have sat (V : Set (↥S)) : p ⁻¹' (p '' V) = ⋃ ρ, act ρ ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨y,hy,e⟩
      obtain ⟨ρ,rfl⟩ := (eq x y).mp e.symm
      exact mem_iUnion.mpr ⟨ρ,hy⟩
    · intro h
      obtain ⟨ρ,hρ⟩ := mem_iUnion.mp h
      exact ⟨_,hρ,((eq x _).mpr ⟨ρ,rfl⟩).symm⟩
  have op : IsOpenMap p := by
    intro V hv
    apply hq.isCoinducing.isOpen_preimage.mp
    change IsOpen (p ⁻¹' (p '' V))
    rw [sat]
    exact isOpen_iUnion fun ρ => hv.preimage (act ρ).continuous
  have cl : IsClosedMap p := by
    intro V hv
    apply hq.isCoinducing.isClosed_preimage.mp
    change IsClosed (p ⁻¹' (p '' V))
    rw [sat]
    exact isClosed_iUnion_of_finite fun ρ => hv.preimage (act ρ).continuous
  have onto : Function.Surjective p := hq.surjective
  have finite (y) : (p ⁻¹' {y}).Finite := by
    obtain ⟨x,rfl⟩ := onto y
    apply (Set.finite_range (fun ρ => act ρ x)).subset
    intro z hz
    obtain ⟨ρ,hρ⟩ := (eq x z).mp (show p z = p x from hz).symm
    exact ⟨ρ,hρ.symm⟩
  have fix (i j : Fin r) : ∃ x, act (Equiv.swap i j) x = x := by
    obtain ⟨x,hx,e⟩ := meet i j
    refine ⟨⟨x,hx⟩,Subtype.ext ?_⟩
    funext l
    change x (Equiv.swap i j l) = x l
    by_cases li : l = i
    · subst l; rw [Equiv.swap_apply_left,e]
    by_cases lj : l = j
    · subst l; rw [Equiv.swap_apply_right,e]
    rw [Equiv.swap_apply_of_ne_of_ne li lj]
  refine ⟨Q,_,p,hq,?_,?_⟩
  · intro x y
    rw [eq]
    exact exists_congr fun ρ => ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  intro z
  obtain ⟨b,rfl⟩ := onto z
  let c : Fin r → C(↥S,↥X) := fun i => ⟨fun x => ⟨x.val i,h _ x.property i⟩,
    ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩
  let o := c ⟨0,by omega⟩ b
  let L := fun x => PathConnectedSpace.somePath x o
  refine orbit_finite hr c o L (fin o) p
    (orbit_surj p op cl onto finite act emp mul eq fix) ?_
    (fun x => fib x o (fun i => L (c i x))) b
  intro i j _
  obtain ⟨y,hy⟩ := fix i j
  refine ⟨y,act (Equiv.swap i j),hy,?_,fun _ => rfl⟩
  apply ContinuousMap.ext
  intro x
  exact ((eq x _).mpr ⟨Equiv.swap i j,rfl⟩).symm
end

end Marked38

namespace Marked38
open Filter
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

lemma rep_of_mem {n : ℕ} {X : Set (HSpace n)} (alg : ProjAlg n X) {x : HSpace n} (hx : x ∈ X) :
    ∃ w : Fin (n+1) → ℂ, w ≠ 0 ∧ projPt w = x := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨w,nw,ex,_⟩ := (eq x).mp hx
  exact ⟨w,nw,ex⟩

lemma trace_point {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) : ∑ j, projPt z (j,j) = 1 := by
  unfold projPt
  rw [← Finset.sum_div, div_self (normSum_ne_zero' hz)]

namespace Segre
/-- Homogeneous evaluation, from @William7743's projective compactness
proof in PR #327251, H2, lines 72–81. -/
lemma eval_scale {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,← hp.degree_eq_sum_deg_support he]
  ring

end Segre

/- The compactness argument is adapted from the merged proof
wp-hodge-conjecture.R2.H1.R2.H2.R1.H1, lines 3216–3258. -/
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [Segre.eval_scale hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)


open Metric
open Path.Homotopic.Quotient

set_option maxHeartbeats 1400000 in
theorem smooth_basis {n d : ℕ} {X : Set (HSpace n)} (h : SmoothProj n d X)
    (x : ↥X) (O : Set (↥X)) (hO : O ∈ 𝓝 x) :
    ∃ W : Set (↥X), IsOpen W ∧ x ∈ W ∧ W ⊆ O ∧ IsPathConnected W ∧
      ∀ {a b : ↥X} (p q : Path a b), range p ⊆ W → range q ⊆ W → mk p = mk q := by
  obtain ⟨U,V,g,k,⟨op,dg,nz⟩,ov,xv,im,ck,kg,_⟩ := h.2.2 _ x.property
  let f := fun a => projPt (g a)
  have cf : ContinuousOn f U := by
    intro a ha
    have cont := dg.continuousOn.continuousAt (op.mem_nhds ha)
    have pc : ContinuousAt (projPt (n := n)) (g a) := by
      apply continuousAt_pi.mpr
      intro ij
      exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
        (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul
          (continuous_apply i).star)).continuousAt (normSum_ne_zero' (nz _ ha).1)
    exact (pc.comp cont).continuousWithinAt
  let L : Set (↥X) := Subtype.val ⁻¹' V
  have back (z : ↥X) (hz : z ∈ L) : k z.val ∈ U ∧ f (k z.val) = z.val := by
    obtain ⟨a,ha,ea⟩ := (show z.val ∈ f '' U by rw [show f '' U = X ∩ V from im]; exact ⟨z.property,hz⟩)
    have e : k z.val = a := (congrArg k ea.symm).trans (kg _ ha)
    rw [e]
    exact ⟨ha,ea⟩
  have cx := back x xv
  obtain ⟨A,AO,oA,xA⟩ := _root_.mem_nhds_iff.mp hO
  obtain ⟨E,oE,eE⟩ := isOpen_induced_iff.mp oA
  have he : f (k x.val) ∈ E := by rw [cx.2]; exact (show x ∈ Subtype.val ⁻¹' E by rw [eE]; exact xA)
  obtain ⟨ε,hε,hD⟩ := Metric.mem_nhds_iff.mp (inter_mem (op.mem_nhds cx.1)
    ((cf.continuousAt (op.mem_nhds cx.1)).preimage_mem_nhds (oE.mem_nhds he)))
  let D := Metric.ball (k x.val) ε
  let W : Set (↥X) := L ∩ (k ∘ Subtype.val) ⁻¹' D
  have ch : ContinuousOn (k ∘ Subtype.val) L :=
    ck.comp continuous_subtype_val.continuousOn (fun z hz => ⟨z.property,hz⟩)
  have ow : IsOpen W := ch.isOpen_inter_preimage (ov.preimage continuous_subtype_val) isOpen_ball
  have xw : x ∈ W := ⟨xv,mem_ball_self hε⟩
  let F : C(↥D,↥X) := ⟨fun a => ⟨f a.val,(nz _ (hD a.property).1).2⟩,
    (continuousOn_iff_continuous_restrict.mp (cf.mono (show D ⊆ U from fun _ hz => (hD hz).1))).subtype_mk _⟩
  have inv (z : ↥X) (hz : z∈W) : F ⟨k z.val,hz.2⟩ = z := Subtype.ext (back z hz.1).2
  have eqw : range F = W := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      have ha := (hD a.property).1
      refine ⟨(show f a.val ∈ X ∩ V by rw [← im]; exact ⟨_,ha,rfl⟩).2,?_⟩
      change k (projPt (g a.val)) ∈ D
      rw [kg _ ha]
      exact a.property
    exact fun hz => ⟨_,inv _ hz⟩
  haveI : ContractibleSpace ↥D := (convex_ball _ _).contractibleSpace ⟨_,mem_ball_self hε⟩
  refine ⟨W,ow,xw,?_,?_,?_⟩
  · intro z hz
    apply AO
    rw [← eE]
    change z.val ∈ E
    rw [← (back z hz.1).2]
    exact (hD hz.2).2
  · rw [← eqw]
    exact isPathConnected_range F.continuous
  intro a b p q hp hq
  let a' : ↥D := ⟨k a.val,(hp ⟨0,p.source⟩).2⟩
  let b' : ↥D := ⟨k b.val,(hp ⟨1,p.target⟩).2⟩
  have lift (w : Path a b) (hw : range w ⊆ W) :
      ∃ w' : Path a' b', HEq (mk (w'.map F.continuous)) (mk w) := by
    let w' : Path a' b' := ⟨⟨fun t => ⟨k (w t).val,(hw ⟨t,rfl⟩).2⟩,
      (ch.comp_continuous w.continuous (fun t => (hw ⟨t,rfl⟩).1)).subtype_mk _⟩,
      Subtype.ext (congrArg (k ∘ Subtype.val) w.source),Subtype.ext (congrArg (k ∘ Subtype.val) w.target)⟩
    exact ⟨w',Path.Homotopic.hpath_hext (fun t => inv _ (hw ⟨t,rfl⟩))⟩
  obtain ⟨w,hw⟩ := lift p hp
  obtain ⟨v,hv⟩ := lift q hq
  have e := Path.Homotopic.Quotient.eq.mpr ((SimplyConnectedSpace.paths_homotopic w v).map F)
  exact eq_of_heq (hw.symm.trans ((heq_of_eq e).trans hv))

theorem smooth_path {n d : ℕ} {X : Set (HSpace n)} (h : SmoothProj n d X) :
    PathConnectedSpace ↥X := by
  letI : ConnectedSpace ↥X := isConnected_iff_connectedSpace.mp h.2.1
  haveI : LocallyPathConnectedSpace ↥X := by
    refine LocPathConnectedSpace.of_bases (p:=fun x (W : Set (↥X)) =>
      IsOpen W ∧ x ∈ W ∧ IsPathConnected W) (s:=fun _ W => W) ?_ (fun _ _ hw => hw.2.2)
    intro x
    apply Filter.hasBasis_iff.mpr
    intro O
    constructor
    · intro hO
      obtain ⟨W,o,m,s,p,_⟩ := smooth_basis h x O hO
      exact ⟨W,⟨o,m,p⟩,s⟩
    rintro ⟨W,⟨o,m,_⟩,s⟩
    exact mem_of_superset (o.mem_nhds m) s
  exact PathConnectedSpace.of_locPathConnectedSpace

set_option maxHeartbeats 1100000 in
theorem unpack_path {n m N d : ℕ} {X : Set (HSpace n)}
    (ax : ProjAlg n X) {S : Set (Fin (m+1) → HSpace n)} (hS : ∀ x∈S, ∀ i, x i∈X)
    (h : Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))
    (sm : SmoothProj N d ((fun x : Fin (m+1) → HSpace n =>
      fun ij => ∏ i,x i (h ij.1 i,h ij.2 i)) '' S)) :
    PathConnectedSpace ↥S := by
  let slice (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) (a : Fin m → Fin (n+1)) (j : Fin (n+1)) :
      Fin (N+1) :=
    e.symm (i.insertNth (α := fun _ => Fin (n+1)) j a)

  let matProd (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (x : Fin (m+1) → (Fin (n+1) × Fin (n+1) → ℂ)) : (Fin (N+1) × Fin (N+1) → ℂ) :=
    fun a => ∏ i, x i (e a.1 i, e a.2 i)

  let traceSlot (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) (x : (Fin (N+1) × Fin (N+1) → ℂ)) : (Fin (n+1) × Fin (n+1) → ℂ) :=
    fun a => ∑ b : Fin m → Fin (n+1), x (slice e i b a.1, slice e i b a.2)

  have trace_product (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) (x : Fin (m+1) → (Fin (n+1) × Fin (n+1) → ℂ))
      (hx : ∀ b, ∑ j, x b (j,j) = 1) :
      traceSlot e i (matProd e x) = x i := by
    funext a
    unfold traceSlot matProd slice
    have h (b : Fin m → Fin (n+1)) :
        (∏ u, x u (e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.1 b)) u,
          e (e.symm (i.insertNth (α := fun _ => Fin (n+1)) a.2 b)) u)) =
          x i a * ∏ t : Fin m, x (i.succAbove t) (b t, b t) := by
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Equiv.apply_symm_apply, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    simp_rw [h]
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun t : Fin m => fun j : Fin (n+1) =>
      x (i.succAbove t) (j,j))]
    simp [hx]

  let project (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) (i : Fin (m+1)) : C(HSpace N, HSpace n) :=
    ⟨traceSlot e i, continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_apply _⟩

  let pack (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) : C(Fin (m+1) → HSpace n,HSpace N) :=
    ⟨matProd e,by unfold matProd; fun_prop⟩

  let unpack (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) : C(HSpace N,Fin (m+1) → HSpace n) :=
    ⟨fun z i => project e i z,continuous_pi fun i => (project e i).continuous⟩

  have unpack_pack (e : (Fin (N+1) ≃ (Fin (m+1) → Fin (n+1)))) {X : Set (HSpace n)} (ax : ProjAlg n X)
      {x : Fin (m+1) → HSpace n} (hx : ∀ i, x i ∈ X) : unpack e (pack e x) = x := by
    funext i
    apply trace_product e i x
    intro j
    obtain ⟨w,nw,ew⟩ := rep_of_mem ax (hx j)
    rw [← ew]
    exact trace_point nw

  have inv : unpack h '' (pack h '' S) = S := by
    ext x
    constructor
    · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
      rwa [unpack_pack h ax (hS _ hy)]
    · intro hx
      exact ⟨_,⟨_,hx,rfl⟩,unpack_pack h ax (hS _ hx)⟩
  have hp : IsPathConnected (pack h '' S) := (isPathConnected_iff_pathConnectedSpace).mpr
    (smooth_path sm)
  exact isPathConnected_iff_pathConnectedSpace.mp (inv ▸ hp.image (unpack h).continuous)

theorem fg_torsion {G : Type} [Group G] [Group.FG G] :
    Finite {a : Abelianization G // IsOfFinOrder a} := by
  let A := Abelianization G
  haveI : Group.FG A := Group.fg_of_surjective (QuotientGroup.mk'_surjective (commutator G))
  let T := CommGroup.torsion A
  haveI : Group.FG ↥T := by
    apply (Group.fg_iff_subgroup_fg T).mpr
    apply (Subgroup.fg_iff_add_fg T).mpr
    let P := T.toAddSubgroup.toIntSubmodule
    exact (Submodule.fg_iff_addSubgroup_fg P).mp (IsNoetherian.noetherian P)
  exact CommGroup.finite_of_fg_torsion ↥T (fun x =>
    isOfFinOrder_iff_pow_eq_one.mpr (by
      obtain ⟨k,hk,he⟩ := (show IsOfFinOrder x.val from x.property).exists_pow_eq_one
      exact ⟨k,hk,Subtype.ext he⟩))

open FundamentalGroup
open scoped unitInterval

set_option maxHeartbeats 960000 in
lemma subdivide {X : Type} [TopologicalSpace X] {b : X}
    (p : ∀ x : X, Path b x) (K : Subgroup (FundamentalGroup X b))
    (W : X → Set X) (op : ∀ x, IsOpen (W x)) (mem : ∀ x, x ∈ W x)
    (h : ∀ x y z (u : Path x y), range u ⊆ W z →
      fromPath ((mk (p x)).trans ((mk u).trans (mk (p y)).symm)) ∈ K) :
    K = ⊤ := by
  let F := fun x y (u : Path x y) => fromPath ((mk (p x)).trans ((mk u).trans (mk (p y)).symm))
  have join (x y z) (u : Path x y) (v : Path y z) :
      F x z (u.trans v) = F y z v * F x y u := by
    change (mk (p x)).trans ((mk (u.trans v)).trans (mk (p z)).symm) =
      ((mk (p x)).trans ((mk u).trans (mk (p y)).symm)).trans
        ((mk (p y)).trans ((mk v).trans (mk (p z)).symm))
    rw [mk_trans,trans_assoc,trans_assoc,trans_assoc,← trans_assoc (mk (p y)).symm,symm_trans,refl_trans]
  have part (α : Path b b) : F b b α ∈ K := by
    obtain ⟨t,t0,mono,⟨n,tn⟩,small⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval (fun x => (op x).preimage α.continuous)
        (fun i _ => mem_iUnion.mpr ⟨α i,mem _⟩)
    have step (j : ℕ) : F _ _ (α.subpath 0 (t j)) ∈ K := by
      induction j with
      | zero =>
        rw [t0,Path.subpath_self]
        simp only [F,mk_refl,refl_trans,trans_symm]
        exact K.one_mem
      | succ j ih =>
        obtain ⟨z,hz⟩ := small j
        have e : mk (α.subpath 0 (t (j+1))) =
            mk ((α.subpath 0 (t j)).trans (α.subpath (t j) (t (j+1)))) :=
          (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath α _ _ _⟩).symm
        have eqF : F _ _ (α.subpath 0 (t (j+1))) =
            F _ _ ((α.subpath 0 (t j)).trans (α.subpath (t j) (t (j+1)))) := by
          unfold F; rw [e]
        rw [eqF,join]
        refine K.mul_mem (h _ _ z _ ?_) ih
        rw [Path.range_subpath,uIcc_of_le (mono (Nat.le_succ j))]
        exact image_subset_iff.mpr hz
    have cast {a c : X} (ha : a = b) (hc : c = b) :
        F _ _ (α.cast ha hc) = F b b α := by subst a c; rfl
    have v := step n
    rw [tn _ le_rfl,Path.subpath_zero_one,cast] at v
    exact v
  apply top_unique
  intro x _
  let y := fromPath (mk (p b))
  obtain ⟨α,hα⟩ := mk_surjective (y*x*y⁻¹).toPath
  have eq : F b b α = x := by
    unfold F
    rw [hα]
    change y⁻¹ * (y*x*y⁻¹) * y = x
    group
  exact eq ▸ part α

set_option maxHeartbeats 1600000 in
theorem smooth_torsion {n d : ℕ} {X : Set (HSpace n)} (h : SmoothProj n d X)
    (b : ↥X) : Finite {a : Abelianization (FundamentalGroup ↥X b) // IsOfFinOrder a} := by
  haveI : PathConnectedSpace ↥X := smooth_path h
  haveI : CompactSpace ↥X := isCompact_iff_compactSpace.mp (projective_compact h.1)
  choose V vo vm _ _ uniq using fun x => smooth_basis h x univ univ_mem
  obtain ⟨ε,hε,small⟩ := lebesgue_number_lemma_of_metric isCompact_univ vo
    (fun x _ => mem_iUnion.mpr ⟨x,vm x⟩)
  choose W wo wm ws wp _ using fun x => smooth_basis h x
    (ball x (ε/6)) (ball_mem_nhds x (by positivity))
  obtain ⟨T,cover⟩ := isCompact_univ.elim_finite_subcover W wo
    (fun x _ => mem_iUnion.mpr ⟨x,wm x⟩)
  have existsCentre (x : ↥X) : ∃ i : ↥T, x ∈ W i.val := by
    obtain ⟨i,u⟩ := mem_iUnion.mp (cover (mem_univ x))
    obtain ⟨hi,wi⟩ := mem_iUnion.mp u
    exact ⟨⟨i,hi⟩,wi⟩
  choose c hc using existsCentre
  choose u hu using fun x => (wp (c x).val).joinedIn _ (wm _) _ (hc x)
  let v := fun i : ↥T => PathConnectedSpace.somePath b i.val
  let p := fun x => (v (c x)).trans (u x)
  let edges := fun i j : ↥T => {g : FundamentalGroup ↥X b |
    ∃ w : Path i.val j.val, range w ⊆ ball i.val ε ∧
      fromPath ((mk (v i)).trans ((mk w).trans (mk (v j)).symm)) = g}
  have unique (i j) : (edges i j).Subsingleton := by
    rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy⟩ := small i.val (mem_univ _)
    rw [uniq y w z (hw.trans hy) (hz.trans hy)]
  let E := ⋃ i, ⋃ j, edges i j
  have fe : E.Finite := finite_iUnion fun i => finite_iUnion fun j => (unique i j).finite
  suffices Group.FG (FundamentalGroup ↥X b) by exact fg_torsion
  refine Group.fg_iff.mpr ⟨E,subdivide p _ W wo wm ?_,fe⟩
  intro x y z w hw
  apply Subgroup.subset_closure
  refine mem_iUnion.mpr ⟨c x,mem_iUnion.mpr ⟨c y, (u x).trans (w.trans (u y).symm),?_,?_⟩⟩
  · have xy : dist x (c x).val < ε/6 := ws _ (hc x)
    have xz : dist z x < ε/6 := by
      rw [dist_comm]; exact ws _ (hw ⟨0,w.source⟩)
    have yz : dist y z < ε/6 := ws _ (hw ⟨1,w.target⟩)
    have cy : dist (c y).val y < ε/6 := by
      rw [dist_comm]; exact ws _ (hc y)
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro a (⟨t,rfl⟩|ha|⟨t,rfl⟩)
    · exact mem_ball.mpr ((show dist (u x t) (c x).val < ε/6 from ws _ (hu _ _)).trans (by linarith))
    · have az : dist a z < ε/6 := ws _ (hw ha)
      exact mem_ball.mpr ((dist_triangle _ z _).trans_lt (by
        linarith [dist_triangle z x (c x).val]))
    · have au : dist (u y t) (c y).val < ε/6 := ws _ (hu _ _)
      apply mem_ball.mpr
      linarith [dist_triangle (u y t) (c y).val y,dist_triangle (u y t) y z,
        dist_triangle (u y t) z x,dist_triangle (u y t) x (c x).val]
  · unfold p
    rw [← mk_symm ((v (c y)).trans (u y)),Path.trans_symm]
    simp only [mk_trans,mk_symm,trans_assoc]

end Marked38

namespace Marked38
open _root_.stdSimplex (continuous_map)

theorem vertex_eq {n : ℕ} {X : Set (HSpace n)} [PathConnectedSpace ↥X] (x : ↥X)
    (v : Dual ℚ (Chain 0 (HSpace n))) (hv : ∀ c, ChainIn X c → v (boundary 0 c) = 0)
    (s : Simplex 0 (HSpace n)) (hs : ∀ t, s t ∈ X) :
    v (single s 1) = v (single (ContinuousMap.const (BarySimplex 0) x.val) 1) := by
  let y : ↥X := ⟨s (_root_.stdSimplex.vertex 0),hs _⟩
  let w := PathConnectedSpace.somePath x y
  let a : Simplex 1 (HSpace n) := ⟨fun t => (w (stdSimplexHomeomorphUnitInterval t)).val,
    continuous_subtype_val.comp (w.continuous.comp stdSimplexHomeomorphUnitInterval.continuous)⟩
  have h (i : Fin 2) (t : BarySimplex 0) :
      simplexFace a i t = a (_root_.stdSimplex.vertex (i.succAbove (0:Fin 1))) := by
    rw [Subsingleton.elim t (_root_.stdSimplex.vertex 0)]
    change a (_root_.stdSimplex.map _ (_root_.stdSimplex.vertex _)) = _
    rw [_root_.stdSimplex.map_vertex]
  have end0 : simplexFace a (0:Fin 2) = s := by
    apply ContinuousMap.ext
    intro t
    rw [h,show (0:Fin 2).succAbove (0:Fin 1) = 1 by decide]
    rw [Subsingleton.elim t (_root_.stdSimplex.vertex 0)]
    exact congrArg Subtype.val w.target
  have end1 : simplexFace a (1:Fin 2) = ContinuousMap.const (BarySimplex 0) x.val := by
    apply ContinuousMap.ext
    intro t
    rw [h,show (1:Fin 2).succAbove (0:Fin 1) = 0 by decide]
    exact congrArg Subtype.val w.source
  have eq := hv (single a 1) (by
    intro f hf t
    by_cases eq : a = f
    · subst f; exact (w _).property
    exact (hf (single_eq_of_ne (Ne.symm eq))).elim)
  rw [boundary,linearCombination_single,one_smul,Fin.sum_univ_two,end0,end1] at eq
  norm_num [single_neg] at eq
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq)

theorem point_cycle {n d : ℕ} {X : Set (HSpace n)} (x : ↥X) :
    let e : Chain 0 (HSpace n) := single (ContinuousMap.const (BarySimplex 0) x.val) 1
    ChainIn X e ∧ IsSmoothChain e ∧ IsCycle e ∧
    (∀ η, OffDiagonalTest X d 0 η → period η e = 0) ∧
    ∃ v : Dual ℚ (Chain 0 (HSpace n)), (∀ c, ChainIn X c → v (boundary 0 c) = 0) ∧ v e = 1 := by
  intro e
  have at_x (s) (hs : e s ≠ 0) : s = ContinuousMap.const (BarySimplex 0) x.val := by
    by_contra ne; exact hs (single_eq_of_ne ne)
  refine ⟨fun s hs t => by rw [at_x s hs]; exact x.property,?_,trivial,?_,?_⟩
  · intro s hs
    rw [at_x s hs]
    exact ⟨fun _ => x.val,fun _ => contDiff_const,fun _ => rfl⟩
  · rintro η ⟨_,a,b,h,ne,_⟩
    omega
  let v : Dual ℚ (Chain 0 (HSpace n)) := linearCombination ℚ (fun _ => (1:ℚ))
  have edge : v.comp (boundary 0) = 0 := by
    apply Finsupp.lhom_ext
    intro s a
    change v (boundary 0 (single s a)) = 0
    rw [boundary,linearCombination_single,map_smul,Fin.sum_univ_two]
    norm_num [v]
  refine ⟨v,fun c _ => ?_,?_⟩
  · exact DFunLike.congr_fun edge c
  simp [v,e]

lemma expand_atom {m : ℕ} {E : Type} [TopologicalSpace E] (z : Chain m E) :
    z = ∑ s∈z.support, z s • single s (1 : ℚ) := by
  simp only [smul_single,smul_eq_mul,mul_one]
  exact (Finsupp.sum_single z).symm

theorem right_point {n m : ℕ} {E : Type} [TopologicalSpace E]
    {X : Set (HSpace n)} [PathConnectedSpace ↥X] (x : ↥X)
    {S : Set E} (z : Chain m E) (hz : ChainIn S z)
    (F G : C(E,HSpace n)) (hG : MapsTo G S X) (j : C(BarySimplex 0,BarySimplex m))
    (v : Dual ℚ (Chain m (HSpace n))) (f : Dual ℚ (Chain 0 (HSpace n)))
    (hf : ∀ c, ChainIn X c → f (boundary 0 c) = 0) :
    (linearCombination ℚ (fun s : Simplex m E =>
      v (single (F.comp (s.comp ⟨_root_.stdSimplex.map id,continuous_map id⟩)) 1) *
      f (single (G.comp (s.comp j)) 1))) z =
    v (lmapDomain ℚ ℚ (fun s : Simplex m E => F.comp s) z) *
    f (single (ContinuousMap.const (BarySimplex 0) x.val) 1) := by
  rw [expand_atom z,map_sum,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have e : s.comp (⟨_root_.stdSimplex.map id,continuous_map id⟩ :
      C(BarySimplex m,BarySimplex m)) = s :=
    ContinuousMap.ext (fun t => congrArg s (_root_.stdSimplex.map_id_apply t))
  have eg := vertex_eq x f hf (G.comp (s.comp j)) (fun t => hG (hz s (mem_support_iff.mp hs) (j t)))
  have mv : lmapDomain ℚ ℚ (fun s : Simplex m E => F.comp s) (single s 1) = single (F.comp s) 1 :=
    Finsupp.mapDomain_single
  rw [map_smul,map_smul,map_smul,linearCombination_single,one_smul,eg,e,mv]
  simp only [smul_eq_mul,mul_assoc]

theorem left_point {n m : ℕ} {E : Type} [TopologicalSpace E]
    {X : Set (HSpace n)} [PathConnectedSpace ↥X] (x : ↥X)
    {S : Set E} (z : Chain m E) (hz : ChainIn S z)
    (F G : C(E,HSpace n)) (hG : MapsTo G S X) (j : C(BarySimplex 0,BarySimplex m))
    (v : Dual ℚ (Chain m (HSpace n))) (f : Dual ℚ (Chain 0 (HSpace n)))
    (hf : ∀ c, ChainIn X c → f (boundary 0 c) = 0) :
    (linearCombination ℚ (fun s : Simplex m E =>
      f (single (G.comp (s.comp j)) 1) *
      v (single (F.comp (s.comp ⟨_root_.stdSimplex.map (fun i : Fin (m+1) => (⟨0+i.val,by omega⟩ : Fin (m+1))),continuous_map _⟩)) 1))) z =
    v (lmapDomain ℚ ℚ (fun s : Simplex m E => F.comp s) z) *
    f (single (ContinuousMap.const (BarySimplex 0) x.val) 1) := by
  rw [expand_atom z,map_sum,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s hs
  have e : s.comp (⟨_root_.stdSimplex.map (fun i : Fin (m+1) => (⟨0+i.val,by omega⟩ : Fin (m+1))),continuous_map _⟩ :
      C(BarySimplex m,BarySimplex m)) = s :=
    by
      apply ContinuousMap.ext
      intro t
      apply congrArg s
      change _root_.stdSimplex.map (fun i : Fin (m+1) => (⟨0+i.val,by omega⟩ : Fin (m+1))) t = t
      rw [show (fun i : Fin (m+1) => (⟨0+i.val,by omega⟩ : Fin (m+1))) = id from
        funext (fun _ => Fin.ext (Nat.zero_add _))]
      exact _root_.stdSimplex.map_id_apply t
  have eg := vertex_eq x f hf (G.comp (s.comp j)) (fun t => hG (hz s (mem_support_iff.mp hs) (j t)))
  have mv : lmapDomain ℚ ℚ (fun s : Simplex m E => F.comp s) (single s 1) = single (F.comp s) 1 :=
    Finsupp.mapDomain_single
  rw [map_smul,map_smul,map_smul,linearCombination_single,one_smul,eg,e,mv]
  simp only [smul_eq_mul]; ring

set_option maxHeartbeats 800000 in
theorem two_marks {A : Type} [CommRing A] [Algebra ℚ A]
    (τ : A →ₗ[ℚ] ℚ) (t : ℕ) (u v w : A) (P : Fin (t+2) → Fin (t+2) → ℚ)
    (h : ∀ c i, ((t+2:ℕ):ℚ) * P c i = τ (if c=i then u else v*w)) :
    ∑ c, ∑ i, P c i = τ (u + ((t:A)+1)*v*w) := by
  have row (c : Fin (t+2)) :
      ((t+2:ℕ):ℚ) * ∑ i, P c i = τ u + ((t:ℚ)+1)*τ (v*w) := by
    rw [Finset.mul_sum]
    have entry (i) : ((t+2:ℕ):ℚ) * P c i =
        (if c=i then τ u - τ (v*w) else 0) + τ (v*w) := by
      rw [h]
      by_cases e : c = i <;> simp [e]
    simp_rw [entry]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_univ _),
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  have mult : τ (u + ((t:A)+1)*v*w) = τ u + ((t:ℚ)+1)*τ (v*w) := by
    rw [map_add,mul_assoc,add_mul,one_mul,← nsmul_eq_mul,map_add,map_nsmul,nsmul_eq_mul]
    ring
  apply mul_left_cancel₀ (show ((t+2:ℕ):ℚ) ≠ 0 by positivity)
  rw [mult,Finset.mul_sum]
  simp_rw [row]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem diag_sum (t : ℕ) (a b : ℚ) (f : Fin (t+2) → ℚ)
    (h : ∑ i, f i = a) :
    ∑ c : Fin (t+2),∑ _ : Fin (t+2),f c * b = a*b + ((t:ℚ)+1)*(a*1*b) := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul,h]
  push_cast
  ring

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

lemma point_tensor {n r : ℕ} (X : Set (HSpace n)) (h : ProjAlg n X) (x : ↥X) :
    ∃ (N : ℕ) (e : Fin (N+1) ≃ (Fin r → Fin (n+1))),
      SmoothProj N 0 {fun ij => ∏ i, x.val (e ij.1 i, e ij.2 i)} := by
  have ex : ∃ N : ℕ, Nonempty (Fin (N+1) ≃ (Fin r → Fin (n+1))) := by
    let A := Fin r → Fin (n+1)
    have hp : 0 < Fintype.card A := Fintype.card_pos
    refine ⟨Fintype.card A - 1,⟨(finCongr (show Fintype.card A - 1 + 1 = Fintype.card A by omega)).trans
      (Fintype.equivFin A).symm⟩⟩
  obtain ⟨N,⟨e⟩⟩ := ex
  obtain ⟨w,nw,ew⟩ := rep_of_mem h x.property
  let u := fun j : Fin (N+1) => ∏ i, w (e j i)
  have nu : u ≠ 0 := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp nw
    intro he
    have bad := congrFun he (e.symm fun _ => j)
    simp only [u,Equiv.apply_symm_apply,Pi.zero_apply] at bad
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hj) bad
  have product_star {I : Type} [Fintype I] (f : I → ℂ) :
      star (∏ i, f i) = ∏ i, star (f i) := map_prod (starMulAut : ℂ ≃* ℂ) _ _
  have norm : (∑ a,u a * star (u a)) = ∏ _ : Fin r, ∑ j,w j * star (w j) := by
    rw [Fintype.prod_sum (fun _ : Fin r => fun j => w j * star (w j))]
    apply Fintype.sum_equiv e
    intro a
    simp only [u,product_star,Finset.prod_mul_distrib]
  have eq : projPt u = fun ij => ∏ i,x.val (e ij.1 i,e ij.2 i) := by
    rw [← ew]
    funext a
    unfold projPt
    rw [norm]
    simp only [u,product_star,Finset.prod_div_distrib,Finset.prod_mul_distrib]
  refine ⟨N,e,?_⟩
  rw [← eq]
  refine ⟨projAlg_singleton nu,isConnected_singleton,?_⟩
  intro y _
  refine ⟨univ,univ,fun _ => u,fun _ => 0,⟨isOpen_univ,differentiableOn_const _,
    fun _ _ => ⟨nu,rfl⟩⟩,isOpen_univ,mem_univ _,?_,continuousOn_const,
    fun _ _ => Subsingleton.elim _ _,fun _ _ => Function.injective_of_subsingleton _⟩
  simp

set_option maxHeartbeats 1500000 in
lemma one_point (n : ℕ) (X : Set (HSpace n)) (hs : SmoothProj n 0 X) :
  let d := 0
  let m := 2*d
  let D := Dual ℚ (Chain m (HSpace n))
  let Z := fun v : D => ∀ c, ChainIn X c → v (boundary m c) = 0
  ∃ u : Chain m (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
    (∀ η, OffDiagonalTest X d d η → period η u = 0) ∧
    (∃ l : D, Z l ∧ l u = 1) ∧
  ∃ t₀ : ℕ, ∀ t ≥ t₀, let r := t+2
  let E := Fin r → HSpace n
  let F := fun i : Fin r => (⟨fun x => x i,continuous_apply i⟩ : C(E,HSpace n))
  ∃ S : Set E, (∀ x∈S, ∀ i, x i∈X) ∧ (∀ x∈S, ∀ σ : Equiv.Perm (Fin r), x ∘ σ∈S) ∧
    (∃ (N : ℕ) (h : Fin (N+1) ≃ (Fin r → Fin (n+1))), SmoothProj N d
      ((fun x : E => fun ij => ∏ i, x i (h ij.1 i,h ij.2 i)) '' S)) ∧
    (∃ (Q : Type) (_ : TopologicalSpace Q) (p : ↥S → Q), Topology.IsQuotientMap p ∧
      (∀ x y, p x=p y ↔ ∃ σ : Equiv.Perm (Fin r), y.val=x.val ∘ σ) ∧
      SimplyConnectedSpace Q) ∧
    ∃ z : Chain m E, ChainIn S z ∧ IsCycle z ∧
    ∀ v : D, Z v → ∑ i, v (lmapDomain ℚ ℚ (fun s : Simplex m E => (F i).comp s) z) = v u := by
  obtain ⟨x,hx⟩ := hs.2.1.nonempty
  let y : ↥X := ⟨x,hx⟩
  obtain ⟨hi,sm,cy,per,j⟩ := point_cycle (d:=0) y
  let u : Chain 0 (HSpace n) := single (ContinuousMap.const (BarySimplex 0) x) 1
  refine ⟨u,hi,sm,cy,per,j,0,?_⟩
  intro t _
  let a : Fin (t+2) → HSpace n := fun _ => x
  let S := ({a} : Set (Fin (t+2) → HSpace n))
  let w : Simplex 0 (Fin (t+2) → HSpace n) := ContinuousMap.const _ a
  let z : Chain 0 (Fin (t+2) → HSpace n) := single w ((t+2:ℕ):ℚ)⁻¹
  haveI : Unique ↥S := ⟨⟨⟨a,rfl⟩⟩,fun b => Subtype.ext b.property⟩
  refine ⟨S,?_,?_,?_,?_,z,?_,trivial,?_⟩
  · rintro b hb i
    obtain rfl : b = a := hb
    exact hx
  · intro b hb _
    obtain rfl : b = a := hb
    rfl
  · obtain ⟨N,e,p⟩ := point_tensor (r:=t+2) X hs.1 y
    refine ⟨N,e,?_⟩
    rw [show S = {a} from rfl,image_singleton]
    exact p
  · refine ⟨↥S,inferInstance,id,Topology.IsQuotientMap.id,?_,?_⟩
    · intro b c
      exact ⟨fun _ => ⟨1,congrArg Subtype.val (Subsingleton.elim c b)⟩,fun _ => Subsingleton.elim _ _⟩
    infer_instance
  · intro s ne _
    have same : s = w := by by_contra h; exact ne (single_eq_of_ne h)
    subst s
    rfl
  intro v _
  let f := fun i : Fin (t+2) => (⟨fun x => x i,continuous_apply i⟩ : C(Fin (t+2) → HSpace n,HSpace n))
  have each (i) : v (lmapDomain ℚ ℚ (fun s : Simplex 0 (Fin (t+2) → HSpace n) => (f i).comp s) z) =
      ((t+2:ℕ):ℚ)⁻¹ * v u := by
    have a1 : lmapDomain ℚ ℚ (fun s : Simplex 0 (Fin (t+2) → HSpace n) => (f i).comp s) z =
        ((t+2:ℕ):ℚ)⁻¹ • u := by
      unfold u
      rw [smul_single,smul_eq_mul,mul_one]
      exact mapDomain_single
    rw [a1,map_smul,smul_eq_mul]
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => each i)) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (by positivity),one_mul]

lemma push_id {n m : ℕ} (z : Chain m (HSpace n)) :
    lmapDomain ℚ ℚ (fun s : Simplex m (HSpace n) => (ContinuousMap.id _).comp s) z = z := by
  change mapDomain id z = z
  exact mapDomain_id

end Marked38
open FundamentalGroup
open _root_.stdSimplex (continuous_map)
open Abelianization (of)
open Marked38
namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ n d X, SmoothProj n d X → 2≤d → ∀ k ≤ d,
  let a:=2*(d-k)
  let b:=2*k
  let m:=a+b
  let D:=fun j=>Dual ℚ (Chain j (HSpace n))
  let Z:=fun j (v:D j)=>∀ c, ChainIn X c → v (boundary j c)=0
  let I:=fun j (h:Fin (j+1)→Fin (m+1))=>(⟨_root_.stdSimplex.map h,continuous_map h⟩:C(BarySimplex j,BarySimplex m))
  let P:=fun (E:Type) [TopologicalSpace E] (F G:C(E,HSpace n)) (v:D a) (f:D b)=>
    linearCombination ℚ (fun s:Simplex m E=>
      v (single (F.comp (s.comp (I a fun i=>⟨i.val,by omega⟩))) 1) *
      f (single (G.comp (s.comp (I b fun i=>⟨a+i.val,by omega⟩))) 1))
  let p:=P _ (.id _) (.id _)
  ∃ u:Chain m (HSpace n), ChainIn X u ∧ IsCycle u ∧ (¬∃ c, ChainIn X c ∧ boundary m c=u) ∧
  ∃ e:Chain b (HSpace n), ChainIn X e ∧ IsSmoothChain e ∧ IsCycle e ∧
  (∀ η, OffDiagonalTest X d k η → period η e=0) ∧ ∃ l:D b, Z b l ∧ l e≠0 ∧
  ∃ (g t₀:ℕ) (A:Type) (_:CommRing A) (_:Algebra ℚ A) (J:Ideal A)
    (q:A) (τ:A→ₗ[ℚ]ℚ) (U:D a→ₗ[ℚ]↥J) (V:D b→ₗ[ℚ]↥J),
  let ι:=algebraMap ℚ A
  q∈J ∧ J^(g+1)=⊥ ∧ τ (q^g)≠0 ∧
  ∀ t≥t₀, let r:=t+2
  let E:=Fin r→HSpace n
  let F:=fun i:Fin r=>(⟨fun x=>x i,continuous_apply i⟩:C(E,HSpace n))
  ∃ (S:Set E) (h:∀ x∈S,∀ i,x i∈X), (∀ x∈S,∀ σ:Equiv.Perm (Fin r),x ∘ σ∈S) ∧
  (∃ (N:ℕ) (h:Fin (N+1)≃(Fin r→Fin (n+1))), SmoothProj N d
    ((fun x:E=>fun ij=>∏ i,x i (h ij.1 i,h ij.2 i)) '' S)) ∧
  (∀ i j,∃ x∈S,x i=x j) ∧
  (∀ (b:↥S) (o:↥X) (u:∀i,Path (⟨b.val i,h _ b.property i⟩:↥X) o),
    let G:=FundamentalGroup ↥X o
    let f:=fun x:FundamentalGroup ↥S b=>fun i=>
      fundamentalGroupMulEquivOfPath (u i)
        (FundamentalGroup.map (⟨fun z:↥S=>⟨z.val i,h _ z.property i⟩,((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩:C(↥S,↥X)) b x)
    Function.Injective f ∧ ∀ x:Fin r→G,x∈range f ↔ IsOfFinOrder (∏i,of (x i))) ∧
  ∃ z:Chain m E, ChainIn S z ∧ IsCycle z ∧
  ∀ v f, Z a v → Z b f →
    ∀ c i,(r:ℚ)*P E (F c) (F i) v f z =
    τ (if c=i then ι (p v f u)*(1+q)^(t+1) else (ι (p v l u)+(U v).val)*(ι (f e)+(V f).val)*(1+q)^t)

def H2 : Prop :=
  ∀ n X, SmoothProj n 1 X →
  let d := 1
  let m := 2*d
  let D := Dual ℚ (Chain m (HSpace n))
  let Z := fun v : D => ∀ c, ChainIn X c → v (boundary m c) = 0
  ∃ u : Chain m (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
    (∀ η, OffDiagonalTest X d d η → period η u = 0) ∧
    (∃ l : D, Z l ∧ l u = 1) ∧
  ∃ t₀ : ℕ, ∀ t ≥ t₀, let r := t+2
  let E := Fin r → HSpace n
  let F := fun i : Fin r => (⟨fun x => x i,continuous_apply i⟩ : C(E,HSpace n))
  ∃ S : Set E, (∀ x∈S, ∀ i, x i∈X) ∧ (∀ x∈S, ∀ σ : Equiv.Perm (Fin r), x ∘ σ∈S) ∧
    (∃ (N : ℕ) (h : Fin (N+1) ≃ (Fin r → Fin (n+1))), SmoothProj N d
      ((fun x : E => fun ij => ∏ i, x i (h ij.1 i,h ij.2 i)) '' S)) ∧
    (∃ (Q : Type) (_ : TopologicalSpace Q) (p : ↥S → Q), Topology.IsQuotientMap p ∧
      (∀ x y, p x=p y ↔ ∃ σ : Equiv.Perm (Fin r), y.val=x.val ∘ σ) ∧
      SimplyConnectedSpace Q) ∧
    ∃ z : Chain m E, ChainIn S z ∧ IsCycle z ∧
    ∀ v : D, Z v → ∑ i, v (lmapDomain ℚ ℚ (fun s : Simplex m E => (F i).comp s) z) = v u

set_option maxHeartbeats 7600000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1.H1 := by
  intro hi lo n d X hs k hk
  haveI : PathConnectedSpace ↥X := smooth_path hs
  by_cases big : 2 ≤ d
  · obtain ⟨u,hu,cu,bu,e,he,se,ce,te,l,cl,nl,g,N,A,ca,al,J,q,τ,U,V,hq,nj,top,all⟩ :=
      hi n d X hs big k hk
    refine ⟨u,hu,cu,bu,e,he,se,ce,te,l,cl,nl,g,max N 1,A,ca,al,J,q,τ,U,V,hq,nj,top,?_⟩
    intro t ht
    obtain ⟨S,h,st,⟨m,w,sw⟩,meet,fib,z,hz,cz,formula⟩ := all t (by omega)
    haveI : PathConnectedSpace ↥S := unpack_path hs.1 h w sw
    refine ⟨S,h,st,⟨m,w,sw⟩,marked_quotient (by omega) (smooth_torsion hs) h st meet fib,z,hz,cz,?_⟩
    intro v f hv hf
    exact two_marks τ t _ _ _ _ (formula v f hv hf)
  have curve_or_point :
    ∀ n d X, SmoothProj n d X → d ≤ 1 →
    let m := 2*d
    let D := Dual ℚ (Chain m (HSpace n))
    let Z := fun v : D => ∀ c, ChainIn X c → v (boundary m c) = 0
    ∃ u : Chain m (HSpace n), ChainIn X u ∧ IsSmoothChain u ∧ IsCycle u ∧
      (∀ η, OffDiagonalTest X d d η → period η u = 0) ∧
      (∃ l : D, Z l ∧ l u = 1) ∧
    ∃ t₀ : ℕ, ∀ t ≥ t₀, let r := t+2
    let E := Fin r → HSpace n
    let F := fun i : Fin r => (⟨fun x => x i,continuous_apply i⟩ : C(E,HSpace n))
    ∃ S : Set E, (∀ x∈S, ∀ i, x i∈X) ∧ (∀ x∈S, ∀ σ : Equiv.Perm (Fin r), x ∘ σ∈S) ∧
      (∃ (N : ℕ) (h : Fin (N+1) ≃ (Fin r → Fin (n+1))), SmoothProj N d
        ((fun x : E => fun ij => ∏ i, x i (h ij.1 i,h ij.2 i)) '' S)) ∧
      (∃ (Q : Type) (_ : TopologicalSpace Q) (p : ↥S → Q), Topology.IsQuotientMap p ∧
        (∀ x y, p x=p y ↔ ∃ σ : Equiv.Perm (Fin r), y.val=x.val ∘ σ) ∧
        SimplyConnectedSpace Q) ∧
      ∃ z : Chain m E, ChainIn S z ∧ IsCycle z ∧
      ∀ v : D, Z v → ∑ i, v (lmapDomain ℚ ℚ (fun s : Simplex m E => (F i).comp s) z) = v u := by
    intro r j Y sm small
    interval_cases j
    · exact one_point r Y sm
    · exact lo r Y sm
  obtain ⟨u,hu,su,cu,tu,⟨l,cl,lu⟩,N,all⟩ := curve_or_point n d X hs (by omega)
  have nonbd : ¬∃ c, ChainIn X c ∧ boundary (2*d) c = u := by
    rintro ⟨c,hc,e⟩
    have hu' := cl c hc
    rw [e,lu] at hu'
    exact one_ne_zero hu'
  let x : ↥X := Classical.arbitrary ↥X
  by_cases zero : k = 0
  · subst k
    obtain ⟨he,se,ce,te,j,cj,ej⟩ := point_cycle (d:=d) x
    let e : Chain 0 (HSpace n) := single (ContinuousMap.const (BarySimplex 0) x.val) 1
    refine ⟨u,hu,cu,nonbd,e,he,se,ce,te,j,cj,by rw [ej]; exact one_ne_zero,
      0,N,ℚ,inferInstance,inferInstance,⊥,0,LinearMap.id,0,0,by simp,by simp,by simp,?_⟩
    intro t ht
    obtain ⟨S,h,st,sm,⟨Q,tq,p,hp,orbits,sc⟩,z,hz,cz,formula⟩ := all t ht
    refine ⟨S,h,st,sm,⟨Q,tq,p,hp,orbits,?_⟩,z,hz,cz,?_⟩
    · intro b
      infer_instance
    intro v f hv hf
    let F := fun i : Fin (t+2) => (⟨fun x => x i,continuous_apply i⟩ : C(Fin (t+2) → HSpace n,HSpace n))
    let R : C(BarySimplex 0,BarySimplex (2*d)) :=
      ⟨_root_.stdSimplex.map (fun i => ⟨2*d+i.val,by omega⟩),continuous_map _⟩
    let U := fun c => v (lmapDomain ℚ ℚ (fun s : Simplex (2*d) (Fin (t+2) → HSpace n) => (F c).comp s) z)
    have pair (c i) := right_point x z hz (F c) (F i) (fun y hy => h y hy i) R v f hf
    have pair₀ := right_point x u hu (.id _) (.id _) (fun _ hy => hy) R v f hf
    have pair₁ := right_point x u hu (.id _) (.id _) (fun _ hy => hy) R v j cj
    rw [push_id] at pair₀ pair₁
    have count := diag_sum t (v u) (f e) U (formula v hv)
    refine Eq.trans ?_ (count.trans ?_)
    · exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl fun i _ => pair c i)
    dsimp only [LinearMap.id_apply,LinearMap.zero_apply,ZeroMemClass.coe_zero]
    erw [pair₀,pair₁,ej]
    simp [e]
  have kd : k = d := by omega
  subst k
  have hd : d = 1 := by omega
  subst d
  refine ⟨u,hu,cu,nonbd,u,hu,su,cu,tu,l,cl,by rw [lu]; exact one_ne_zero,
    0,N,ℚ,inferInstance,inferInstance,⊥,0,LinearMap.id,0,0,by simp,by simp,by simp,?_⟩
  intro t ht
  obtain ⟨S,h,st,sm,⟨Q,tq,p,hp,orbits,sc⟩,z,hz,cz,formula⟩ := all t ht
  refine ⟨S,h,st,sm,⟨Q,tq,p,hp,orbits,?_⟩,z,hz,cz,?_⟩
  · intro b
    infer_instance
  intro v f hv hf
  let e : Chain 0 (HSpace n) := single (ContinuousMap.const (BarySimplex 0) x.val) 1
  let F := fun i : Fin (t+2) => (⟨fun x => x i,continuous_apply i⟩ : C(Fin (t+2) → HSpace n,HSpace n))
  let R : C(BarySimplex 0,BarySimplex 2) :=
    ⟨_root_.stdSimplex.map (fun i => ⟨i.val,by omega⟩),continuous_map _⟩
  let U := fun c => f (lmapDomain ℚ ℚ (fun s : Simplex 2 (Fin (t+2) → HSpace n) => (F c).comp s) z)
  have pair (c i) := left_point x z hz (F c) (F i) (fun y hy => h y hy i) R f v hv
  have pair₀ := left_point x u hu (.id _) (.id _) (fun _ hy => hy) R f v hv
  have pair₁ := left_point x u hu (.id _) (.id _) (fun _ hy => hy) R l v hv
  rw [push_id] at pair₀ pair₁
  have count := diag_sum t (f u) (v e) U (formula f hf)
  rw [Finset.sum_comm]
  refine Eq.trans ?_ (count.trans ?_)
  · exact Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl fun i _ => pair c i)
  dsimp only [LinearMap.id_apply,LinearMap.zero_apply,ZeroMemClass.coe_zero]
  rw [pair₀,pair₁,lu]
  simp [e, mul_comm (v e) (f u)] <;> first | exact Or.inl trivial | ring

end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R3_H4_R1_H3_R1_H4_R1_H1_R1
end

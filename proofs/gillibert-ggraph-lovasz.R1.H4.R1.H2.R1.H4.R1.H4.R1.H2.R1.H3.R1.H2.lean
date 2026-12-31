import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

-- Credit: @ArneDeutsch
/- Based on the G-graph conjecture of Luc Gillibert and Claude Opus 5.5,
https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex.
Lean statement by @cenyejinxi. Developed with OpenAI Codex. -/

open OMA.S_gillibert_ggraph_lovasz
namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
def point (s : S) (x : G) : Vertex G S := ⟨s, Quotient.mk _ x⟩
end Gillibert


namespace Gillibert
variable {G : Type} [Group G] {S : Set G}
theorem pt_covers (v : Vertex G S) :
    ∃ x : G, point v.1 x = v := covers v
theorem adj_pt (s t : S) (x : G) (h : s ≠ t) :
    (gGraph G S).Adj (point s x) (point t x) := adj_point s t x h
theorem pt_eq (s : S) (x y : G) :
    point s x = point s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := point_eq s x y
theorem Core.pt_rep_iff (v : Vertex G S) (x : G) :
    point v.1 x = v ↔ Quotient.mk _ x = v.2 := Core.point_rep_iff v x
open scoped Pointwise
theorem Core.adj_product (s t : S) (x y : G) :
    (gGraph G S).Adj (point s x) (point t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) :=
  Core.adj_iff_product s t x y
end Gillibert

section
namespace Gillibert.Core
variable {G : Type} [Group G]

/-- Arcs of the left Cayley digraph. -/
def Step (C : Set G) (x y : G) : Prop := ∃ c ∈ C, y = c * x

def Lists (C U : Set G) : Prop :=
  ∃ l : List G, l.Nodup ∧ l.IsChain (Step C) ∧ ∀ x, x ∈ l ↔ x ∈ U

/-- In a finite group a forward invariant set is invariant under the inverse too. -/
theorem inverse_closed [Finite G] {U : Set G} {h : G}
    (hu : ∀ x ∈ U, h * x ∈ U) (x : G) (hx : x ∈ U) : h⁻¹ * x ∈ U := by
  let f : U → U := fun y => ⟨h * y.1,hu y.1 y.2⟩
  have inj : Function.Injective f := fun y z e =>
    Subtype.ext (mul_left_cancel (congrArg Subtype.val e))
  obtain ⟨y,e⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have eq : h * y.val = x := congrArg Subtype.val e
  rw [← eq, inv_mul_cancel_left]
  exact y.2

theorem cover_of_closed [Finite G] {U : Set G} {H : Subgroup G} {h : G}
    (one : (1:G) ∈ U)
    (left : ∀ y ∈ H, ∀ x ∈ U, y * x ∈ U)
    (step : ∀ x ∈ U, h * x ∈ U) :
    (↑(H ⊔ Subgroup.zpowers h) : Set G) ⊆ U := by
  let L : Subgroup G :=
    { carrier := {g | ∀ x ∈ U, g * x ∈ U}
      one_mem' := fun x hx => by simpa
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      inv_mem' := fun ha => inverse_closed ha }
  have le : H ⊔ Subgroup.zpowers h ≤ L := sup_le (fun _ hx => left _ hx)
    (Subgroup.zpowers_le.mpr step)
  intro x hx
  simpa using (show x * 1 ∈ U from (le hx : x ∈ L) _ one)

/-- Repeat a path in H in successive cosets, joining its last vertex to the next
first by c. Normalization ensures that the translated blocks exhaust the product. -/
theorem extend_lists [Finite G] {C : Set G} {H : Subgroup G}
    (path : Lists C H) {c : G} (hc : c ∈ C) (hn : c ∈ Subgroup.normalizer (H : Set G)) :
    Lists C (H ⊔ Subgroup.zpowers c : Subgroup G) := by
  obtain ⟨l,nd,ch,mem⟩ := path
  have ne := List.ne_nil_of_mem ((mem 1).mpr H.one_mem)
  let a := l.head ne
  let b := l.getLast ne
  have ha : a ∈ H := (mem a).mp (List.head_mem ne)
  have hb : b ∈ H := (mem b).mp (List.getLast_mem ne)
  let d := a⁻¹ * c * b
  let N := Subgroup.normalizer (H : Set G)
  have hd : d ∈ N := N.mul_mem (N.mul_mem (Subgroup.le_normalizer (H.inv_mem ha)) hn)
    (Subgroup.le_normalizer hb)
  let L := H ⊔ Subgroup.zpowers d
  have heq : H ⊔ Subgroup.zpowers c = L := by
    apply le_antisymm
    · refine sup_le le_sup_left (Subgroup.zpowers_le.mpr ?_)
      have hl : H ≤ L := le_sup_left
      have hdl : d ∈ L := (show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)
      have := L.mul_mem (L.mul_mem (hl ha) hdl) (L.inv_mem (hl hb))
      simpa [d, mul_assoc] using this
    · let J := H ⊔ Subgroup.zpowers c
      have hj : H ≤ J := le_sup_left
      have hcj : c ∈ J := (show Subgroup.zpowers c ≤ J from le_sup_right) (Subgroup.mem_zpowers c)
      exact sup_le le_sup_left (Subgroup.zpowers_le.mpr
        (J.mul_mem (J.mul_mem (J.inv_mem (hj ha)) hcj) (hj hb)))
  rw [heq]
  let P (U : Set G) : Prop := U ⊆ L ∧ (1:G) ∈ U ∧
    (∀ y ∈ H, ∀ x ∈ U, y * x ∈ U) ∧
    ∃ (l' : List G) (z : G), l'.Nodup ∧ l'.IsChain (Step C) ∧
      (∀ x, x ∈ l' ↔ x ∈ U) ∧ z ∈ U ∧ l'.getLast? = some (b*z) ∧
      ∀ x ∈ U, d*x ∈ U ∨ ∃ h ∈ H, x = h*z
  have init : P H := by
    refine ⟨show H ≤ L from le_sup_left,H.one_mem,fun _ hy _ hx => H.mul_mem hy hx,
      l,1,nd,ch,mem,H.one_mem,?_,fun x hx => Or.inr ⟨x,hx,(mul_one x).symm⟩⟩
    rw [mul_one, List.getLast?_eq_some_getLast ne]
  obtain ⟨U,_,hp,hm⟩ := Finite.exists_le_maximal (p := P) init
  obtain ⟨us,u1,ul,q,z,qn,qc,qm,zu,qb,advance⟩ := hp
  let w := d*z
  by_cases hw : w ∈ U
  · have eq : U = (L : Set G) := by
      apply Set.Subset.antisymm us
      apply cover_of_closed u1 ul
      intro x hx
      rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact h
      · have ht' := (Subgroup.mem_normalizer_iff.mp hd t).mp ht
        simpa [w,mul_assoc] using ul _ ht' w hw
    exact ⟨q,qn,qc,fun x => (qm x).trans (by rw [eq])⟩
  let V := U ∪ {x | ∃ t ∈ H, x = t*w}
  have wv : w ∈ V := Or.inr ⟨1,H.one_mem,(one_mul w).symm⟩
  have uv : U ⊆ V := Set.subset_union_left
  exfalso
  refine hw (hm (y := V) ?_ uv wv)
  have hl : H ≤ L := le_sup_left
  have wl : w ∈ L := L.mul_mem ((show Subgroup.zpowers d ≤ L from le_sup_right) (Subgroup.mem_zpowers d)) (us zu)
  refine ⟨?_,uv u1,?_,q ++ l.map (· * w),w,?_,?_,?_,wv,?_,?_⟩
  · rintro x (hx|⟨t,ht,rfl⟩)
    · exact us hx
    · exact L.mul_mem (hl ht) wl
  · rintro y hy x (hx|⟨t,ht,rfl⟩)
    · exact uv (ul _ hy _ hx)
    · exact Or.inr ⟨y*t,H.mul_mem hy ht,(mul_assoc _ _ _).symm⟩
  · refine List.nodup_append.mpr ⟨qn,nd.map (Equiv.mulRight w).injective,?_⟩
    intro x hx y hy e
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    subst x
    exact hw (by simpa using ul _ (H.inv_mem ((mem t).mp ht)) _ ((qm _).mp hx))
  · apply qc.append
    · rw [List.isChain_map]
      exact ch.imp (by
        rintro x y ⟨k,hk,rfl⟩
        exact ⟨k,hk,mul_assoc _ _ _⟩)
    · intro x hx y hy
      simp only [qb, List.head?_map,List.head?_eq_some_head ne,Option.map_some,Option.mem_def,
        Option.some.injEq] at hx hy
      subst x y
      exact ⟨c,hc,by change a*w = c*(b*z); unfold w d; group⟩
  · intro x
    rw [List.mem_append,qm,List.mem_map]
    exact or_congr_right ⟨fun ⟨t,ht,e⟩ => ⟨t,(mem t).mp ht,e.symm⟩,
      fun ⟨t,ht,e⟩ => ⟨t,(mem t).mpr ht,e.symm⟩⟩
  · rw [List.getLast?_append,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  · rintro x (hx|hx)
    · rcases advance x hx with h|⟨t,ht,rfl⟩
      · exact Or.inl (uv h)
      · exact Or.inl (Or.inr ⟨d*t*d⁻¹,(Subgroup.mem_normalizer_iff.mp hd t).mp ht,
          by unfold w; group⟩)
    · exact Or.inr hx

theorem lists_of_chain [Finite G] (K : Subgroup G) (C : Set G) (sub : C ⊆ K)
    (chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ C, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G)) : Lists C K := by
  let P (H : Subgroup G) : Prop := H ≤ K ∧ Lists C H
  have init : P ⊥ := ⟨bot_le,[1],by simp,by simp,by simp⟩
  obtain ⟨H,_,⟨hk,path⟩,max⟩ := Finite.exists_le_maximal (p := P) init
  by_cases h : H = K
  · exact h ▸ path
  obtain ⟨c,hc,outside,norm⟩ := chain H (lt_of_le_of_ne hk h)
  have le := max (y := H ⊔ Subgroup.zpowers c)
    ⟨sup_le hk (Subgroup.zpowers_le.mpr (sub hc)),extend_lists path hc norm⟩ le_sup_left
  exact (outside (le ((show Subgroup.zpowers c ≤ H ⊔ Subgroup.zpowers c from le_sup_right) (Subgroup.mem_zpowers c)))).elim

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G}

/-- A common transversal. Every tagged coset has one point of K. -/
structure Transversal (S : Set G) (K : Set G) : Prop where
  cover (s : S) (x : G) : ∃ k ∈ K, point s k = point s x
  unique (s : S) {x y : G} : x ∈ K → y ∈ K → point s x = point s y → x = y

theorem order_tags {T : Type} [Finite T] {a b : T} (ne : a ≠ b) :
    ∃ l : List T, l.Nodup ∧ (∀ t, t ∈ l) ∧ l.head? = some a ∧ l.getLast? = some b := by
  let _ := Fintype.ofFinite T
  let m := ((Finset.univ.erase a).erase b).toList
  have hm : ∀ t, t ∈ m ↔ t ≠ b ∧ t ≠ a := by simp [m]
  refine ⟨a :: (m ++ [b]),?_,?_,rfl,?_⟩
  · have nd : m.Nodup := Finset.nodup_toList _
    simp [hm,ne,List.nodup_append,nd]
    exact fun _ h _ => h
  · intro t
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false,hm]
    by_cases h : t = a
    · exact Or.inl h
    · by_cases k : t = b
      · exact Or.inr (Or.inr k)
      · exact Or.inr (Or.inl ⟨k,h⟩)
  · change ((a::m) ++ [b]).getLast? = some b
    rw [List.getLast?_append]
    rfl

theorem clique_block [Finite S] (x : G) (a b : S) (ne : a ≠ b) :
    ∃ l : List (Vertex G S), l.Nodup ∧ l.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ l ↔ ∃ s : S, point s x = v) ∧
      l.head? = some (point a x) ∧ l.getLast? = some (point b x) := by
  obtain ⟨l,nd,all,hd,tl⟩ := order_tags ne
  let f := fun t : S => point t x
  refine ⟨l.map f, nd.map (fun _ _ h => congrArg Sigma.fst h), ?_,?_,?_,?_⟩
  · rw [List.isChain_map]
    exact (show List.Pairwise (· ≠ ·) l from nd).isChain.imp
      (fun {_ _} h => adj_pt _ _ _ h)
  · simp [f,all]
  · rw [List.head?_map,hd]; rfl
  · rw [List.getLast?_map,tl]; rfl

def CanJoin (a : S) (x y : G) : Prop :=
  ∃ t : S, a ≠ t ∧ (gGraph G S).Adj (point t x) (point a y)

theorem expand_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (x : G) (l : List G) (uniq : (x::l).Nodup) (chain : (x::l).IsChain (CanJoin a))
    (inside : ∀ y ∈ x::l, y ∈ K) :
    ∃ p : List (Vertex G S), p.Nodup ∧ p.IsChain (gGraph G S).Adj ∧
      (∀ v, v ∈ p ↔ ∃ y ∈ x::l, ∃ t : S, point t y = v) ∧ p.head? = some (point a x) := by
  induction l generalizing x with
  | nil =>
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨p,hp,ch,mem,hd,_⟩ := clique_block x a b hb.symm
    exact ⟨p,hp,ch,by simpa using mem,hd⟩
  | cons y l ih =>
    obtain ⟨notmem,tail⟩ := List.nodup_cons.mp uniq
    obtain ⟨t,ne,edge⟩ := chain.rel
    obtain ⟨q,qd,qc,qm,qh⟩ := ih y tail chain.of_cons (fun z hz => inside z (List.mem_cons_of_mem _ hz))
    obtain ⟨p,pd,pc,pm,ph,pt⟩ := clique_block x a t ne
    refine ⟨p++q,List.nodup_append.mpr ⟨pd,qd,?_⟩,pc.append qc ?_,?_,?_⟩
    · intro u hu v hv e
      obtain ⟨s,rfl⟩ := (pm u).mp hu
      obtain ⟨z,hz,r,rfl⟩ := (qm v).mp hv
      have rs : s = r := congrArg Sigma.fst e
      subst r
      exact notmem ((tr.unique s (inside x (by simp))
        (inside z (List.mem_cons_of_mem _ hz)) e).symm ▸ hz)
    · intro u hu v hv
      simp only [pt,qh,Option.mem_def,Option.some.injEq] at hu hv
      subst u v
      exact edge
    · intro v
      rw [List.mem_append,pm,qm]
      constructor
      · rintro (h|⟨z,hz,w⟩)
        · exact ⟨x,by simp,h⟩
        · exact ⟨z,List.mem_cons_of_mem _ hz,w⟩
      · rintro ⟨z,hz,w⟩
        rcases List.mem_cons.mp hz with rfl|h
        · exact Or.inl w
        · exact Or.inr ⟨z,h,w⟩
    · rw [List.head?_append,ph]; rfl

theorem lift_blocks [Finite S] [Nontrivial S] (a : S) {K : Set G} (tr : Transversal S K)
    (l : List G) (nd : l.Nodup) (ch : l.IsChain (CanJoin a)) (mem : ∀ x, x ∈ l ↔ x ∈ K) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  cases l with
  | nil =>
    obtain ⟨k,hk,_⟩ := tr.cover a 1
    exact (List.not_mem_nil ((mem k).mpr hk)).elim
  | cons x l =>
    obtain ⟨p,pd,pc,pm,ph⟩ := expand_blocks a tr x l nd ch (fun y => (mem y).mp)
    refine path_of_order p (by intro h; simp [h] at ph) pc pd ?_
    intro v
    obtain ⟨g,hg⟩ := pt_covers v
    obtain ⟨k,hk,h⟩ := tr.cover v.1 g
    exact (pm v).mpr ⟨k,(mem k).mpr hk,v.1,h.trans hg⟩

end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core

variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

/-- A transition from a tag t at the old representative into a at the new one. -/
def moves (a : S) (K : Subgroup G) : Set G :=
  {z | z ∈ K ∧ ∃ t : S, a ≠ t ∧
       z ∈ (Subgroup.zpowers (a : G) : Set G) * (Subgroup.zpowers (t : G) : Set G)}

theorem move_joins (a : S) {x y : G} (step : Step (moves a K) x y) : CanJoin a x y := by
  obtain ⟨z,⟨_,t,hne,h⟩,rfl⟩ := step
  exact ⟨t,hne,(adj_product _ _ _ _).mpr ⟨hne.symm, by rwa [mul_inv_cancel_right]⟩⟩

theorem transversal_mul (tr : Transversal S K) (s : S) (x : G) :
    ∃ h ∈ Subgroup.zpowers (s : G), ∃ k ∈ K, h*k = x := by
  obtain ⟨k,hk,h⟩ := tr.cover s x
  exact ⟨x*k⁻¹,(pt_eq s _ _).mp h,k,hk,inv_mul_cancel_right _ _⟩

/-- All of K can be reached using the transition elements and their inverses. -/
theorem moves_generate (hc : (gGraph G S).Connected) (tr : Transversal S K)
    (a : S) (H : Subgroup G) (hk : H ≤ K) (incl : moves a K ⊆ H) : K ≤ H := by
  let A := Subgroup.zpowers (a : G)
  let U := (A : Set G) * (H : Set G)
  have base : (1:G) ∈ U := ⟨1,A.one_mem,1,H.one_mem,one_mul _⟩
  have keep : ∀ t : S, ∀ h ∈ Subgroup.zpowers (t : G), ∀ x ∈ U, h*x ∈ U := by
    rintro t h ht x ⟨r,hr,l,hl,rfl⟩
    by_cases ne : a = t
    · subst t
      exact ⟨h*r,A.mul_mem ht hr,l,hl,mul_assoc _ _ _⟩
    let T := Subgroup.zpowers (t : G)
    obtain ⟨v,hv,k,hk',eq⟩ := transversal_mul tr t r
    have memk : k ∈ H := by
      apply H.inv_mem_iff.mp
      apply incl
      refine ⟨K.inv_mem hk', t,ne,r⁻¹,A.inv_mem hr,v,hv,?_⟩
      rw [← eq]; group
    obtain ⟨u,hu,j,hj,ej⟩ := transversal_mul tr a (h*v)
    have memj : j ∈ H := by
      apply incl
      refine ⟨hj,t,ne,u⁻¹,A.inv_mem hu,h*v,T.mul_mem ht hv,?_⟩
      rw [← ej]; exact inv_mul_cancel_left _ _
    exact ⟨u,hu,j*(k*l),H.mul_mem memj (H.mul_mem memk hl),
      by change u * (j * (k*l)) = h * (r*l); rw [← mul_assoc,ej,← eq]; group⟩
  intro x hx
  obtain ⟨r,hr,k,h,e⟩ := mem_of_connected hc U base keep x
  have same : point a k = point a x := (pt_eq _ _ _).mpr (by rw [← e,mul_inv_cancel_right]; exact hr)
  exact tr.unique a (hk h) hx same ▸ h

theorem path_of_transversal [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (tr : Transversal S K) (a : S)
    (comm : ∀ x ∈ K, ∀ y ∈ K, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have chain : ∀ H : Subgroup G, H < K →
      ∃ c ∈ moves a K, c ∉ H ∧ c ∈ Subgroup.normalizer (H : Set G) := by
    intro H h
    have bad : ¬moves a K ⊆ H := fun sub => h.not_ge (moves_generate hc tr a H h.le sub)
    obtain ⟨c,hc',out⟩ := Set.not_subset.mp bad
    refine ⟨c,hc',out,Subgroup.mem_normalizer_iff.mpr ?_⟩
    intro y
    constructor
    · intro hy
      rw [comm c hc'.1 y (h.le hy),mul_inv_cancel_right]
      exact hy
    · intro hy
      have hyk : y ∈ K := by
        have := K.mul_mem (K.mul_mem (K.inv_mem hc'.1) (h.le hy)) hc'.1
        simpa [mul_assoc] using this
      rwa [comm c hc'.1 y hyk,mul_inv_cancel_right] at hy
  obtain ⟨l,nd,ch,mem⟩ := lists_of_chain K (moves a K) (fun _ hx => hx.1) chain
  exact lift_blocks a tr l nd (ch.imp (fun {_ _} h => move_joins a h)) mem


end Gillibert.Core
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G}

/-- A choice of generator for each of the two order-three cyclic subgroups.
The orientation may change without changing the graph. -/
structure Pair (s t : S) (a b : G) : Prop where
  ne : s ≠ t
  all : ∀ u : S, u = s ∨ u = t
  left : Subgroup.zpowers (s : G) = Subgroup.zpowers a
  right : Subgroup.zpowers (t : G) = Subgroup.zpowers b
  acube : a ^ 3 = 1
  bcube : b ^ 3 = 1

variable {s t : S}
theorem Pair.flip (p : Pair s t a b) : Pair t s b a :=
  ⟨p.ne.symm,fun u => (p.all u).symm,p.right,p.left,p.bcube,p.acube⟩

theorem Pair.left_inv (p : Pair s t a b) : Pair s t a⁻¹ b :=
  ⟨p.ne,p.all,by rw [Subgroup.zpowers_inv,p.left],p.right,
    by rw [inv_pow,p.acube,inv_one],p.bcube⟩

theorem Pair.right_inv (p : Pair s t a b) : Pair s t a b⁻¹ :=
  ⟨p.ne,p.all,p.left,by rw [Subgroup.zpowers_inv,p.right],
    p.acube,by rw [inv_pow,p.bcube,inv_one]⟩

theorem cube_mul (h : a ^ 3 = 1) : a*a = a⁻¹ := by
  apply (inv_eq_of_mul_eq_one_left (show (a*a)*a = 1 by simpa [pow_succ] using h)).symm

theorem mem_three {x : G} (h : a ^ 3 = 1) (hx : x ∈ Subgroup.zpowers a) :
    x = 1 ∨ x = a ∨ x = a⁻¹ := by
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  rw [zpow_eq_zpow_emod i (show a ^ (3 : ℤ) = 1 by simpa using h)]
  rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with e|e|e
  · exact Or.inl (by rw [e,zpow_zero])
  · exact Or.inr (Or.inl (by rw [e,zpow_one]))
  · exact Or.inr (Or.inr (by rw [e,zpow_ofNat,pow_two,cube_mul h]))

theorem Pair.ambient (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (L : Subgroup G) (ha : a ∈ L) (hb : b ∈ L) : L = ⊤ := by
  apply top_unique
  rw [← Core.generates hc, Subgroup.closure_le]
  intro x hx
  change (⟨x,hx⟩ : S).val ∈ L
  rcases p.all ⟨x,hx⟩ with e|e
  · rw [e, ← Subgroup.zpowers_le,p.left]
    exact Subgroup.zpowers_le.mpr ha
  · rw [e, ← Subgroup.zpowers_le,p.right]
    exact Subgroup.zpowers_le.mpr hb

theorem Pair.trace_comm [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (comm : a*b = b*a) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply Core.path_of_two_permuting hc vt s t p.ne p.all
  rw [p.left,p.right]
  have commute (x : G) (hx : x ∈ Subgroup.zpowers a) (y : G)
      (hy : y ∈ Subgroup.zpowers b) : x*y=y*x := by
    obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨j,rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
    exact ((show Commute a b from comm).zpow_left i).zpow_right j
  ext g
  constructor
  · rintro ⟨y,hy,x,hx,rfl⟩
    exact ⟨x,hx,y,hy,commute x hx y hy⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,hy,x,hx,(commute x hx y hy).symm⟩

def kernelPair (a b : G) := Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)

theorem left_step : a*b⁻¹ ∈ kernelPair a b :=
  (show Subgroup.zpowers (a*b⁻¹) ≤ kernelPair a b from le_sup_left) (Subgroup.mem_zpowers _)
theorem right_step : a⁻¹*b ∈ kernelPair a b :=
  (show Subgroup.zpowers (a⁻¹*b) ≤ kernelPair a b from le_sup_right) (Subgroup.mem_zpowers _)

theorem Pair.left_conj (p : Pair s t a b) :
    a * (a*b⁻¹) * a⁻¹ = (a⁻¹*b) * (a*b⁻¹)⁻¹ := by
  rw [← mul_assoc, cube_mul p.acube, mul_inv_rev, inv_inv,
    ← mul_assoc (a⁻¹*b), mul_assoc a⁻¹ b, cube_mul p.bcube]

theorem Pair.right_conj (_p : Pair s t a b) :
    a * (a⁻¹*b) * a⁻¹ = (a*b⁻¹)⁻¹ := by group

theorem Pair.kernel_normal (p : Pair s t a b) (hc : (gGraph G S).Connected) :
    (kernelPair a b).Normal := by
  let K := kernelPair a b
  have ha : a ∈ Subgroup.normalizer (K : Set G) := by
    rw [Subgroup.mem_normalizer_iff_map_conj_eq]
    change Subgroup.map (MulAut.conj a).toMonoidHom
      (Subgroup.zpowers (a*b⁻¹) ⊔ Subgroup.zpowers (a⁻¹*b)) = K
    rw [Subgroup.map_sup,MonoidHom.map_zpowers,MonoidHom.map_zpowers]
    change Subgroup.zpowers (a*(a*b⁻¹)*a⁻¹) ⊔ Subgroup.zpowers (a*(a⁻¹*b)*a⁻¹) = K
    rw [p.left_conj,p.right_conj,Subgroup.zpowers_inv]
    apply le_antisymm
    · exact sup_le (Subgroup.zpowers_le.mpr (K.mul_mem right_step (K.inv_mem left_step)))
        le_sup_left
    · refine sup_le le_sup_right (Subgroup.zpowers_le.mpr ?_)
      let L := Subgroup.zpowers (a⁻¹*b * (a*b⁻¹)⁻¹) ⊔ Subgroup.zpowers (a*b⁻¹)
      have lh : a⁻¹*b * (a*b⁻¹)⁻¹ ∈ L := (show _ ≤ L from le_sup_left) (Subgroup.mem_zpowers _)
      have rh : a*b⁻¹ ∈ L := (show _ ≤ L from le_sup_right) (Subgroup.mem_zpowers _)
      simpa only [inv_mul_cancel_right] using L.mul_mem lh rh
  have hb : b ∈ Subgroup.normalizer (K : Set G) := by
    simpa using (Subgroup.normalizer (K : Set G)).mul_mem ha
      (Subgroup.le_normalizer (show a⁻¹*b ∈ K from right_step))
  exact Subgroup.normalizer_eq_top_iff.mp (p.ambient hc _ ha hb)

theorem Pair.transversal (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (outside : a ∉ kernelPair a b) :
    Core.Transversal S (kernelPair a b) := by
  let K := kernelPair a b
  have normal : K.Normal := p.kernel_normal hc
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have eq : q a = q b := by
    have h : q (a*b⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have outb : b ∉ K := by
    intro hb
    exact outside (by simpa using K.mul_mem left_step hb)
  constructor
  · intro r x
    let L := Subgroup.comap q (Subgroup.zpowers (q r))
    have same : Subgroup.zpowers (q r) = Subgroup.zpowers (q a) := by
      rw [← MonoidHom.map_zpowers, ← MonoidHom.map_zpowers]
      rcases p.all r with e|e
      · rw [e,p.left]
      · rw [e,p.right,MonoidHom.map_zpowers,MonoidHom.map_zpowers,eq]
    have top : L = ⊤ := by
      apply p.ambient hc
      · exact Subgroup.mem_comap.mpr (by rw [same]; exact Subgroup.mem_zpowers _)
      · exact Subgroup.mem_comap.mpr (by rw [same,eq]; exact Subgroup.mem_zpowers _)
    have hx : q x ∈ Subgroup.zpowers (q r) := Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro r x y hx hy e
    have h := (pt_eq _ _ _).mp e
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases p.all r with he|he
    · rw [he,p.left] at h
      rcases mem_three p.acube h with h'|h'|h'
      · exact h'
      · exact (outside (show a ∈ K by rwa [← h'])).elim
      · exact (outside (K.inv_mem_iff.mp (h' ▸ hK))).elim
    · rw [he,p.right] at h
      rcases mem_three p.bcube h with h'|h'|h'
      · exact h'
      · exact (outb (h' ▸ hK)).elim
      · exact (outb (K.inv_mem_iff.mp (h' ▸ hK))).elim

theorem Pair.trace_normal [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (norm : a⁻¹*b ∈ Subgroup.normalizer (Subgroup.zpowers (a*b⁻¹) : Set G)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  let X := Subgroup.zpowers (a*b⁻¹)
  let Y := Subgroup.zpowers (a⁻¹*b)
  let K := kernelPair a b
  by_cases inside : a ∈ K
  · have kl : K ≤ Subgroup.normalizer (X : Set G) :=
      sup_le Subgroup.le_normalizer (Subgroup.zpowers_le.mpr norm)
    have yx : a⁻¹*b ∈ X := (Subgroup.mem_normalizer_iff.mp (kl inside) _).mpr
      (by rw [p.right_conj]; exact X.inv_mem (Subgroup.mem_zpowers _))
    have ax : a ∈ X := (show K ≤ X from sup_le le_rfl (Subgroup.zpowers_le.mpr yx)) inside
    have bx : b ∈ X := by simpa using X.mul_mem ax yx
    exact p.trace_comm hc vt (setLike_mul_comm ax bx)
  · have nt : Nontrivial S := ⟨s,t,p.ne⟩
    let C := Core.moves s K
    have x : a*b⁻¹ ∈ C := by
      refine ⟨left_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a,Subgroup.mem_zpowers _,b⁻¹,
        (Subgroup.zpowers b).inv_mem (Subgroup.mem_zpowers _),rfl⟩
    have y : a⁻¹*b ∈ C := by
      refine ⟨right_step,t,p.ne,?_⟩
      rw [p.left,p.right]
      exact ⟨a⁻¹,(Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers _),
        b,Subgroup.mem_zpowers _,rfl⟩
    have base : Core.Lists C ((⊥ : Subgroup G) : Set G) := ⟨[1],by simp,by simp,by simp⟩
    have first : Core.Lists C X := by
      simpa only [bot_sup_eq] using Core.extend_lists base x (by rw [Subgroup.mem_normalizer_iff_map_conj_eq, Subgroup.map_bot])
    obtain ⟨l,nd,ch,mem⟩ := Core.extend_lists first y norm
    exact Core.lift_blocks s (p.transversal hc inside) l nd
      (ch.imp (fun {_ _} h => Core.move_joins _ h)) mem

theorem Pair.trace_short [Finite G] (p : Pair s t a b) (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S))
    (rel : a⁻¹*b * (a*b⁻¹) = (a*b⁻¹) * (a⁻¹*b) ∨
      a⁻¹*b * (a*b⁻¹) = (a*b⁻¹)⁻¹ * (a⁻¹*b)) :
    ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian := by
  apply p.trace_normal hc vt
  rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  change Subgroup.zpowers ((a⁻¹*b) * (a*b⁻¹) * (a⁻¹*b)⁻¹) = _
  rcases rel with h|h
  · rw [h,mul_inv_cancel_right]
  · rw [h,mul_inv_cancel_right,Subgroup.zpowers_inv]


end Gillibert.Two
end

section
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
namespace Gillibert.Two

variable {G : Type} [Group G] {S : Set G} {a b : G} {s t : S}

def HasPath (S : Set G) : Prop :=
  ∃ (u v : Vertex G S) (q : (gGraph G S).Walk u v), q.IsHamiltonian

private theorem rotate_eq {x y : G} (h : x*y=1) : y*x=1 := by
  rw [← inv_eq_of_mul_eq_one_right h, inv_mul_cancel]

theorem Pair.hex_normal (p : Pair s t a b)
    (h : a*b*a*b*a*b=1) :
    (a⁻¹*b)*(a*b⁻¹) = (a*b⁻¹)*(a⁻¹*b) := by
  have ba : (b*a) ^ 3 = 1 := by
    calc
      _ = b * (a*b*a*b*a*b) * b⁻¹ := by rw [pow_succ,pow_two];group
      _ = 1 := by rw [h]; simp
  have inv : ((b*a)⁻¹)^3 = 1 := by rw [inv_pow,ba,inv_one]
  apply mul_left_cancel (a := a)
  apply mul_right_cancel (b := b)
  calc
    _ = b*a := by group
    _ = ((b*a)⁻¹)*((b*a)⁻¹) := by rw [cube_mul inv,inv_inv]
    _ = _ := by
      rw [mul_inv_rev]
      conv_lhs =>
        lhs
        lhs
        rw [← cube_mul p.acube]
      conv_lhs =>
        rhs
        rhs
        rw [← cube_mul p.bcube]
      group

section
variable [Finite G] (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include hc vt

theorem Pair.trace_hex (p : Pair s t a b) (h : a*b*a*b*a*b = 1) : HasPath S :=
  p.trace_short hc vt (Or.inl (p.hex_normal h))

theorem Pair.trace_4 (p : Pair s t a b) (h : a*b*a*b=1) : HasPath S := by
  have hx : b*a*b = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  apply p.right_inv.trace_hex hc vt
  calc
    _ = a*b*(b*a*b)*(b*a*b)*b := by
      rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = a*b*a*b := by rw [hx,mul_assoc (a*b),cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]
    _ = 1 := h

theorem Pair.trace_4a (p : Pair s t a b) (h : a*b*a*b⁻¹=1) : HasPath S := by
  have e : b*a*b⁻¹ = a⁻¹ := by
    apply (inv_eq_of_mul_eq_one_right ?_).symm
    simpa only [mul_assoc] using h
  have e' : b*a⁻¹*b⁻¹ = a := by
    calc
      _ = (b*a*b⁻¹)⁻¹ := by group
      _ = a := by rw [e,inv_inv]
  have e'' : a = a⁻¹ := by
    calc
      _ = b^3*a*(b^3)⁻¹ := by rw [p.bcube];simp
      _ = b*(b*(b*a*b⁻¹)*b⁻¹)*b⁻¹ := by rw [pow_succ,pow_two];group
      _ = a⁻¹ := by rw [e,e',e]
  apply p.trace_comm hc vt
  calc
    _ = (b*a*b⁻¹)*b := by rw [e,← e'']
    _ = _ := by group

theorem Pair.trace_4b (p : Pair s t a b) (h : a*b*a⁻¹*b⁻¹=1) : HasPath S := by
  apply p.trace_comm hc vt
  apply mul_inv_eq_one.mp
  rw [mul_inv_rev, ← mul_assoc, h]

theorem Pair.trace_mixed (p : Pair s t a b) (h : a*b*a*b*a*b⁻¹=1) : HasPath S := by
  have rel : (a*b)^3 = b⁻¹ := by
    calc
      _ = (a*b*a*b*a*b⁻¹)*(b*b) := by rw [pow_succ,pow_two];group
      _ = _ := by rw [h,cube_mul p.bcube,one_mul]
  have c : Commute (a*b) b := by
    have d := (Commute.refl (a*b)).pow_right 3
    rw [rel] at d
    simpa only [inv_inv] using d.inv_right
  apply p.trace_comm hc vt
  exact mul_right_cancel (b := b) (by rw [c.eq, ← mul_assoc])

theorem Pair.trace_conj (p : Pair s t a b) (h : a*b*a*b*a⁻¹*b⁻¹ = 1) : HasPath S := by
  have rel : (a*b)^2 = b*a := by
    apply mul_inv_eq_one.mp
    rw [mul_inv_rev]; simpa only [pow_two,mul_assoc] using h
  apply p.right_inv.trace_short hc vt
  left
  rw [inv_inv, show a⁻¹*b⁻¹=(b*a)⁻¹ by group, ← rel]
  exact ((Commute.refl (a*b)).pow_left 2).inv_left

theorem Pair.trace_braid (p : Pair s t a b) (h : a*b*a = b*a*b) : HasPath S := by
  apply p.trace_short hc vt
  right
  calc
    _ = a⁻¹*(b*a*b)*b := by rw [← cube_mul p.bcube]; simp only [mul_assoc]
    _ = b*a*b := by rw [← h];group;exact h.symm
    _ = _ := by
      rw [mul_inv_rev, inv_inv, ← mul_assoc (b*a⁻¹),mul_assoc b a⁻¹,
        cube_mul (show (a⁻¹)^3=1 by rw [inv_pow,p.acube,inv_one]),inv_inv]

theorem Pair.trace_opposite (p : Pair s t a b) (h : a*b*a⁻¹*b*a*b⁻¹=1) : HasPath S := by
  apply p.right_inv.trace_braid hc vt
  apply mul_inv_eq_one.mp
  calc
    _ = (a*b⁻¹) * (a*b*a⁻¹*b*a*b⁻¹) * (a*b⁻¹)⁻¹ := by group
    _ = _ := by rw [h];simp

end
section
variable [Finite G] (conn : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
include conn vt

theorem Pair.trace_word4 (p : Pair s t a b) (c d : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (rel : a*b*c*d = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rw [hc,hd] at rel
  · apply p.trace_4 conn vt
    exact rel
  · apply p.trace_4a conn vt
    exact rel
  · apply p.flip.trace_4a conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_4b conn vt
    exact rel

theorem Pair.trace_word6 (p : Pair s t a b) (c d e f : G)
    (hc : c = a ∨ c = a⁻¹)
    (hd : d = b ∨ d = b⁻¹)
    (he : e = a ∨ e = a⁻¹)
    (hf : f = b ∨ f = b⁻¹)
    (rel : a*b*c*d*e*f = 1) : HasPath S := by
  rcases hc with hc|hc <;>
    rcases hd with hd|hd <;>
    rcases he with he|he <;>
    rcases hf with hf|hf <;>
    rw [hc,hd,he,hf] at rel
  · apply p.trace_hex conn vt
    exact rel
  · apply p.trace_mixed conn vt
    exact rel
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    exact rel
  · apply p.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a*b⁻¹*a⁻¹) (y := b)
      (by simpa only [mul_assoc] using rel)
  · apply p.right_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b*a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_opposite conn vt
    exact rel
  · apply p.flip.right_inv.trace_mixed conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a) (y := b*a⁻¹*b*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.flip.left_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹) (y := b⁻¹*a*b⁻¹)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.trace_opposite conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b*a⁻¹*b⁻¹) (y := a⁻¹*b)
      (by simpa only [mul_assoc] using rel)
  · apply p.left_inv.right_inv.trace_conj conn vt
    simpa only [mul_assoc,inv_inv] using rotate_eq (x := a*b) (y := a⁻¹*b⁻¹*a⁻¹*b⁻¹)
      (by simpa only [mul_assoc] using rel)



end
end Gillibert.Two
end

section
/- Equal cyclic orders give a matching between any two layers by Hall's theorem. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical
open Finset
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem count_coset [Fintype G] (s : S) (c : Cycles (s : G)) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) = c).card =
      orderOf (s : G) := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep c
  rw [← Nat.card_zpowers]
  let A := Subgroup.zpowers (s : G)
  let _ := Fintype.ofFinite A
  change _ = Nat.card A
  rw [Nat.card_eq_fintype_card, ← card_univ]
  have h (x : G) : (Quotient.mk _ x : Cycles (s:G)) = Quotient.mk _ z ↔ x*z⁻¹ ∈ A :=
    by rw [eq_comm,Quotient.eq,QuotientGroup.rightRel_apply]
  refine card_bij' (fun x hx => (⟨x*z⁻¹,(h x).mp (mem_filter.mp hx).2⟩ : A))
    (fun a _ => a.val*z) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact mem_filter.mpr ⟨mem_univ _,(h _).mpr (by rw [mul_inv_cancel_right]; exact a.2)⟩
  · intro x _
    exact inv_mul_cancel_right _ _
  · intro a _
    exact Subtype.ext (mul_inv_cancel_right _ _)

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  let _ := Fintype.ofFinite (Cycles (s : G))
  let p := fun x : G => (Quotient.mk _ x : Cycles (s:G))
  rw [card_filter,← sum_fiberwise _ p]
  calc
    _ = ∑ c : Cycles (s : G), if c ∈ D then orderOf (s : G) else 0 := by
      apply sum_congr rfl
      intro c _
      have h : ∑ x ∈ univ.filter (fun x => p x = c), (if p x ∈ D then 1 else 0) =
          ∑ _x ∈ univ.filter (fun x => p x = c), (if c ∈ D then (1:ℕ) else 0) :=
        sum_congr rfl fun x hx => if_congr (by rw [(mem_filter.mp hx).2]) rfl rfl
      rw [h,sum_const,show (univ.filter fun x => p x = c).card = _ from count_coset s c]
      split <;> simp
    _ = _ := by rw [← sum_filter]; simp

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) ≃ Cycles (t : G), ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t:G))
  let R (c : Cycles (s:G)) (d : Cycles (t:G)) :=
    ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d
  have pos := orderOf_pos (s : G)
  have hc : Nat.card (Cycles (s:G)) = Nat.card (Cycles (t:G)) := by
    apply Nat.eq_of_mul_eq_mul_right pos
    rw [General.classes_mul_order,eq,General.classes_mul_order]
  suffices ∃ f, Function.Injective f ∧ ∀ x, R x (f x) by
    obtain ⟨f,inj,hf⟩ := this
    exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨inj,hc⟩),hf⟩
  apply (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp
  intro D
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [← count_layer s D,eq,← count_layer t]
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr
    ⟨mem_univ _,Quotient.mk _ x,(mem_filter.mp hx).2,x,rfl,rfl⟩⟩

theorem layer_permutation [Finite G] (σ : Equiv.Perm S)
    (ord : ∀ s : S, orderOf (s:G) = orderOf (σ s:G)) (ne : ∀ s, σ s ≠ s) :
    ∃ f : Equiv.Perm (Vertex G S), ∀ v, (f v).1 = σ v.1 ∧ (gGraph G S).Adj v (f v) := by
  choose e he using fun s : S => layer_matching s (σ s) (ord s)
  refine ⟨Equiv.sigmaCongr σ e,?_⟩
  rintro ⟨s,c⟩
  exact ⟨rfl,(ne s).symm,he s c⟩


end Gillibert.Core
end

section
/- A directed version of the maximal-trail argument, allowing multiple edges and loops.
   Labels E have tails l, and the head map is a permutation of the tail map. -/
namespace Gillibert.Core.Directed
open scoped Classical
open Finset
variable {E A : Type} {l r : E → A} {x y z : A} {e : E} {s t : List E}

inductive Trail (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trail l r x x []
  | cons (e : E) {y : A} {s : List E} :
      Trail l r (r e) y s → Trail l r (l e) y (e :: s)

theorem Trail.append (p : Trail l r x y s) (q : Trail l r y z t) :
    Trail l r x z (s ++ t) := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

theorem Trail.split (p : Trail l r x y s) (h : e ∈ s) :
    ∃ a b, s = a ++ e::b ∧ Trail l r x (l e) a ∧ Trail l r (r e) y b := by
  induction p with
  | nil => simp at h
  | @cons i y s step ih =>
    rcases List.mem_cons.mp h with rfl|hs
    · exact ⟨[],s,rfl,.nil _,step⟩
    · obtain ⟨a,b,eq,h₁,h₂⟩ := ih hs
      exact ⟨i::a,b,by rw [eq]; rfl,.cons _ h₁,h₂⟩

theorem Trail.boundary [DecidableEq E] (p : Trail l r x y s)
    (nd : s.Nodup) (f : A → ℤ) :
    ∑ e ∈ s.toFinset, (f (l e) - f (r e)) = f x - f y := by
  induction p with
  | nil => simp
  | @cons i y s _ ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hi),ih hs]
    abel

theorem Trail.first (h : Trail l r x y (e :: s)) : x = l e := by
  cases h
  rfl

theorem Trail.chain (p : Trail l r x y s) :
    s.IsChain (fun i j => r i = l j) := by
  induction p with
  | nil => simp
  | @cons i y s step ih =>
    cases s with
    | nil => simp
    | cons j u =>
      apply List.isChain_cons_cons.mpr
      exact ⟨step.first,ih⟩

theorem euler [Finite E] [Nonempty E] (l r : E → A)
    (balanced : ∃ f : Equiv.Perm E, ∀ e, l (f e) = r e)
    (linked : ∀ U : Set A, (∃ i, r i ∈ U) →
      (∀ i, r i ∈ U → l i ∈ U) → ∀ i, r i ∈ U) :
    ∃ s : List E, s.Nodup ∧ (∀ i, i ∈ s) ∧ s.IsChain (fun i j => r i = l j) := by
  let _ := Fintype.ofFinite E
  let T := {t : Finset E // ∃ x y s, Trail l r x y s ∧ s.Nodup ∧ s.toFinset = t}
  let i₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l i₀,l i₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨t,mt⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,tr,nd,eq⟩ := t.property
  have incoming : ∀ {a b u}, Trail l r a b u → s.Perm u →
      ∀ i, r i = a → i ∈ s := by
    intro a b u p perm i h
    subst a
    by_contra miss
    have nd' := List.nodup_cons.mpr ⟨show i ∉ u from fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩
    have le := mt ⟨_,_,_,_,.cons i p,nd',rfl⟩
    change (i::u).toFinset.card ≤ t.val.card at le
    rw [← eq,List.toFinset_card_of_nodup nd',List.toFinset_card_of_nodup nd,
        List.length_cons,perm.length_eq] at le
    omega
  have closes : x = y := by
    by_contra ne
    let f : A → ℤ := fun a => if a=x then 1 else 0
    have le : ∑ i ∈ s.toFinset, (f (l i) - f (r i)) ≤
        ∑ i, (f (l i) - f (r i)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro i _ h
      have hn : r i ≠ x := fun e => h (List.mem_toFinset.mpr (incoming tr (.refl _) i e))
      simp [f,hn]; split <;> decide
    obtain ⟨σ,hσ⟩ := balanced
    have same := Equiv.sum_comp σ (fun i => f (l i))
    simp only [hσ] at same
    rw [tr.boundary nd,Finset.sum_sub_distrib,same,sub_self] at le
    simp [f,Ne.symm ne] at le
  subst y
  let U := {a | ∃ u, Trail l r a a u ∧ s.Perm u}
  have back (i : E) (h : r i ∈ U) : i ∈ s := by
    obtain ⟨u,p,perm⟩ := h
    exact incoming p perm i rfl
  have stable (i : E) (h : r i ∈ U) : l i ∈ U := by
    obtain ⟨a,b,e,p,q⟩ := tr.split (back i h)
    exact ⟨(i::b) ++ a,(Trail.cons i q).append p,by rw [e]; exact List.perm_append_comm⟩
  have seed : ∃ i, r i ∈ U := by
    cases s with
    | nil =>
      have le := mt ⟨_,_,_,[i₀],.cons i₀ (.nil _),by simp,rfl⟩
      change [i₀].toFinset.card ≤ t.val.card at le
      simp [← eq] at le
    | cons i p =>
      obtain ⟨σ,hσ⟩ := balanced
      refine ⟨σ.symm i,?_⟩
      rw [← hσ, σ.apply_symm_apply]
      rw [← tr.first]
      exact ⟨_,tr,.refl _⟩
  exact ⟨s,nd,fun i => back i (linked U seed stable i),tr.chain⟩

end Gillibert.Core.Directed
end

section
/- An interchangeable class of departures forms a complete bipartite graph
with its set of matched arrivals. Collapse each such class to a node,
then use the vertices of the original graph as arcs of a directed tour. -/
open scoped Classical
namespace Gillibert.Core
variable {V : Type} [Finite V]

theorem stable_iff (f : Equiv.Perm V) (P : V → Prop)
    (step : ∀ v, P (f v) → P v) (v : V) : P v ↔ P (f v) := by
  refine ⟨fun h => ?_,step v⟩
  let g : Subtype P → Subtype P := fun u => ⟨f.symm u.1, step _ (by simpa using u.2)⟩
  have inj : Function.Injective g := fun _ _ e => Subtype.ext (f.symm.injective
    (congrArg Subtype.val e))
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective inj ⟨v,h⟩
  have e : f.symm w = v := congrArg Subtype.val hw
  rw [← e,f.apply_symm_apply]
  exact w.property

theorem switch_path [DecidableEq V] {A : Type} [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let l := fun v => c (f.symm v)
  have link : ∀ U : Set A, (∃ i, c i ∈ U) →
      (∀ i, c i ∈ U → l i ∈ U) → ∀ i, c i ∈ U := by
    rintro U ⟨i,hi⟩ back j
    let P := fun k => c k ∈ U
    refine linked P (stable_iff f P ?_) (fun x y e => by simp [P,e]) i j hi
    intro k hk
    simpa [l] using back (f k) hk
  obtain ⟨s,nd,all,chain⟩ := Directed.euler l c ⟨f,fun v => by simp [l]⟩ link
  refine path_of_order s ?_ (chain.imp ?_) nd all
  · intro e
    simpa [e] using all (Classical.arbitrary V)
  · intro i j h
    simpa using edge i (f.symm j) h


end Gillibert.Core
end

section
/- A cyclic schedule of layers works if all transitions but possibly one
are unions of complete bipartite components. The final arbitrary matching
does not break connectivity. -/
open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise
namespace Gillibert.Core
variable {G : Type} [Group G] {S : Set G}

theorem square_of_permute {v w u q : Vertex G S} (e : v.1 = u.1) (e' : w.1 = q.1)
    (perm : (Subgroup.zpowers (v.1 : G) : Set G) * (Subgroup.zpowers (w.1 : G) : Set G) =
      (Subgroup.zpowers (w.1 : G) : Set G) * (Subgroup.zpowers (v.1 : G) : Set G))
    (vw : (gGraph G S).Adj v w) (uw : (gGraph G S).Adj u w) (uq : (gGraph G S).Adj u q) :
    (gGraph G S).Adj v q := by
  obtain ⟨ne,x,hvx,hwx⟩ := vw
  obtain ⟨_,y,huy,hwy⟩ := uw
  obtain ⟨_,z,huz,hqz⟩ := uq
  have a : z*y⁻¹ ∈ Subgroup.zpowers (v.1:G) := by
    rw [e]
    exact (pt_eq _ _ _).mp (((pt_rep_iff u _).mpr huy).trans
      ((pt_rep_iff u _).mpr huz).symm)
  have b : y*x⁻¹ ∈ Subgroup.zpowers (w.1:G) := (pt_eq _ _ _).mp
    (((pt_rep_iff w _).mpr hwx).trans ((pt_rep_iff w _).mpr hwy).symm)
  have ab : z*x⁻¹ ∈ (Subgroup.zpowers (q.1:G) : Set G) * (Subgroup.zpowers (v.1:G) : Set G) := by
    rw [← e',← perm]
    exact ⟨_,a,_,b,by group⟩
  have h := (adj_product v.1 q.1 x z).mpr ⟨e' ▸ ne,ab⟩
  rwa [(pt_rep_iff v _).mpr hvx,(pt_rep_iff q _).mpr hqz] at h

theorem ignore_one {T : Type} [Finite T] {σ : Equiv.Perm T}
    (cyc : σ.IsCycleOn Set.univ) (b : T) (P : T → Prop)
    (step : ∀ t, t ≠ b → (P t ↔ P (σ t))) (s t : T) : P s ↔ P t := by
  have all (r : T) : P r ↔ P (σ r) := by
    by_cases h : P b
    · exact stable_iff σ P (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).mpr hx) r
    · apply not_iff_not.mp
      exact stable_iff σ (fun v => ¬P v) (fun x hx => by
        by_cases e : x = b
        · exact e.symm ▸ h
        exact (step x e).not.mpr hx) r
  obtain ⟨n,rfl⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ s) (Set.mem_univ t)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (all _)

theorem at_witness (P : Vertex G S → Prop)
    (same : ∀ x : G, ∀ s t : S, P (point s x) ↔ P (point t x))
    (hc : (gGraph G S).Connected) (v w : Vertex G S) (hv : P v) : P w := by
  have h := hc.preconnected v w
  rw [SimpleGraph.reachable_eq_reflTransGen] at h
  induction h with
  | refl => exact hv
  | @tail a b _ adj ih =>
    obtain ⟨_,x,ha,hb⟩ := adj
    have e := same x a.1 b.1
    rw [(pt_rep_iff a _).mpr ha,(pt_rep_iff b _).mpr hb] at e
    exact e.mp ih

theorem path_of_schedule [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) (b : S)
    (perm : ∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  obtain ⟨f,hf⟩ := layer_permutation σ (fun s => General.equal_orders vt s (σ s)) ne
  let c (v : Vertex G S) := {w | w.1 = σ v.1 ∧ (gGraph G S).Adj v w}
  have sub (v u w : Vertex G S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    intro q hq
    refine ⟨e.symm ▸ hq.1,square_of_permute e (h.1.trans (by rw [e]; exact hq.1.symm))
      ?_ h.2 k.2 hq.2⟩
    rw [h.1]
    exact perm _ good
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color
  refine at_witness P ?_ hc
  intro x
  apply ignore_one cyc b
  intro s good
  let v := point s x
  let w := point (σ s) x
  let u := f.symm w
  have hw : w ∈ c v := ⟨rfl,adj_pt s (σ s) x (ne s).symm⟩
  have hw' : w ∈ c u := by
    have hu : f u ∈ c u := hf _
    rwa [show f u = w from f.apply_symm_apply w] at hu
  have e : v.1 = u.1 := σ.injective (hw.1.symm.trans hw'.1)
  have eq := Set.Subset.antisymm (sub u v w e.symm (e ▸ good) hw' hw) (sub v u w e good hw hw')
  have := (color v u eq).trans (matchP u)
  rwa [show f u = w from f.apply_symm_apply w] at this

theorem path_of_permute [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (perm : ∀ s t : S, (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (t : G) : Set G) =
      (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  obtain ⟨σ,cyc,_⟩ := (Set.countable_univ (α := S)).exists_cycleOn
  exact path_of_schedule hc vt σ cyc (Classical.arbitrary _) fun s _ => perm s _

theorem path_of_comm [Finite G] [Nontrivial S]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (comm : ∀ x y : G, x*y = y*x) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_permute hc vt
  intro s t
  ext x
  constructor <;> rintro ⟨a,ha,b,hb,rfl⟩ <;> exact ⟨b,hb,a,ha,comm _ _⟩


end Gillibert.Core
end

section
/-! # The translation subgroup for the (3,3,3) relations

For a, b and (a*b)⁻¹ of order three, the kernel from the two-tag
calculation has two commuting generators. The third generator gives
the same quotient element as the other two. -/

namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem connected (s : S) (gen : Subgroup.closure S = ⊤) : (gGraph G S).Connected := by
  let R := (gGraph G S).Reachable
  have join (t u : S) (x : G) : R (point t x) (point u x) := by
    by_cases h : t = u
    · subst u; exact .rfl
    exact (adj_pt _ _ _ h).reachable
  have go (y : G) : ∀ x : G, R (point s x) (point s (y*x)) := by
    have mem : y ∈ Subgroup.closure S := gen.symm ▸ (Subgroup.mem_top y)
    refine Subgroup.closure_induction (p := fun y _ => ∀ x : G, R (point s x) (point s (y*x)))
      ?_ ?_ ?_ ?_ mem
    · intro a ha x
      let t : S := ⟨a,ha⟩
      have eq : point t x = point t (a*x) :=
        (pt_eq _ _ _).mpr (by rw [mul_inv_cancel_right]; exact Subgroup.mem_zpowers _)
      exact (join s t x).trans (eq.symm ▸ join t s (a*x))
    · intro x; rw [one_mul]
    · intro a b _ _ ha hb x
      rw [mul_assoc]
      exact (hb x).trans (ha _)
    · intro a _ ha x
      simpa using (ha (a⁻¹*x)).symm
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨point s 1,?_⟩
  intro v
  obtain ⟨x,hx⟩ := pt_covers v
  exact (show R (point s 1) (point s x) by simpa using go x 1).trans
    ((join s v.1 x).trans (by rw [hx]))

theorem kernel_comm {a b : G} (h : a⁻¹*b * (a*b⁻¹) = a*b⁻¹ * (a⁻¹*b)) :
    ∀ x ∈ kernelPair a b, ∀ y ∈ kernelPair a b, x*y = y*x := by
  let P := ({a*b⁻¹,a⁻¹*b} : Set G)
  have he : kernelPair a b = Subgroup.closure P := by
    rw [kernelPair,Subgroup.zpowers_eq_closure,Subgroup.zpowers_eq_closure,← Subgroup.closure_union]
    rfl
  have hc : IsMulCommutative (Subgroup.closure P) := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy
    simp only [P,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact h.symm
    · exact h
    · rfl
  rw [he]
  exact fun _ hx _ hy => setLike_mul_comm hx hy

theorem cube_transversal (hc : (gGraph G S).Connected)
    (cube : ∀ s : S, (s : G) ^ 3 = 1) (K : Subgroup G) [K.Normal]
    (a : G) (outside : a ∉ K)
    (images : ∀ s : S, Subgroup.zpowers (QuotientGroup.mk' K s) =
      Subgroup.zpowers (QuotientGroup.mk' K a)) :
    Core.Transversal S K := by
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  constructor
  · intro s x
    let L := Subgroup.comap q (Subgroup.zpowers (q s))
    have top : L = ⊤ := by
      apply top_unique
      rw [← Core.generates hc,Subgroup.closure_le]
      intro t ht
      apply Subgroup.mem_comap.mpr
      rw [images s,← images ⟨t,ht⟩]
      exact Subgroup.mem_zpowers _
    have hx : q x ∈ Subgroup.zpowers (q s) :=
      Subgroup.mem_comap.mp (show x ∈ L by rw [top];trivial)
    rw [← MonoidHom.map_zpowers] at hx
    obtain ⟨y,hy,ey⟩ := Subgroup.mem_map.mp hx
    exact ⟨y⁻¹*x, by
      change y⁻¹*x ∈ K
      rw [← ker,MonoidHom.mem_ker,map_mul,map_inv,ey,inv_mul_cancel],
      (pt_eq _ _ _).mpr (by simpa using hy)⟩
  · intro s x y hx hy e
    have out : (s : G) ∉ K := by
      intro h
      have hs : q s = 1 := MonoidHom.mem_ker.mp (ker.symm ▸ h)
      have ha := Subgroup.mem_zpowers (q a)
      rw [← images s,hs,Subgroup.zpowers_one_eq_bot,Subgroup.mem_bot] at ha
      exact outside (ker ▸ MonoidHom.mem_ker.mpr ha)
    have hK := K.mul_mem hy (K.inv_mem hx)
    apply Eq.symm
    apply mul_inv_eq_one.mp
    rcases mem_three (cube s) ((pt_eq _ _ _).mp e) with h|h|h
    · exact h
    · exact (out (h ▸ hK)).elim
    · exact (out (K.inv_mem_iff.mp (h ▸ hK))).elim

end
end Gillibert.General.Tri
end

section
/-! # A Hamiltonian path from a three-term relation between cubic generators -/
namespace Gillibert.General.Tri
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem generator {a x : G} (h : a^3 = 1) (hx : x ∈ Subgroup.zpowers a) (ne : x ≠ 1) :
    Subgroup.zpowers a = Subgroup.zpowers x ∧ x^3 = 1 := by
  rcases (mem_three h hx).resolve_left ne with rfl|rfl
  · exact ⟨rfl,h⟩
  · exact ⟨Subgroup.zpowers_inv.symm,by rw [inv_pow,h,inv_one]⟩

theorem cube_relation [Finite G] (hc : (gGraph G S).Connected)
    (vt : IsVertexTransitive (gGraph G S)) (cube : ∀ s : S, (s : G) ^ 3 = 1)
    (a b c : S) (ab : a ≠ b) (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (x y z : G) (hx : x ∈ Subgroup.zpowers (a : G)) (hy : y ∈ Subgroup.zpowers (b : G))
    (hz : z ∈ Subgroup.zpowers (c : G)) (nx : x ≠ 1) (ny : y ≠ 1) (nz : z ≠ 1)
    (rel : x*y*z=1) :
    ∃ (u v : Vertex G S) (w : (gGraph G S).Walk u v), w.IsHamiltonian := by
  obtain ⟨ax,cx⟩ := generator (cube a) hx nx
  obtain ⟨by',cy⟩ := generator (cube b) hy ny
  obtain ⟨cz,cub⟩ := generator (cube c) hz nz
  have inv : z = (x*y)⁻¹ := (inv_eq_of_mul_eq_one_right rel).symm
  let T := ({(a : G),(b : G)} : Set G)
  let A : T := ⟨a,by simp [T]⟩
  let B : T := ⟨b,by simp [T]⟩
  have nt : Nontrivial S := ⟨a,b,ab⟩
  have pair : Pair A B x y := by
    refine ⟨fun h => ab (Subtype.ext (congrArg (fun t : T => t.val) h)),?_,ax,by',cx,cy⟩
    intro t
    have d := t.property
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at d
    exact d.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have gen : Subgroup.closure T = ⊤ := by
    have ha := Subgroup.subset_closure A.property
    have hb := Subgroup.subset_closure B.property
    have h₁ := (Subgroup.zpowers_le.mpr ha) hx
    have h₂ := (Subgroup.zpowers_le.mpr hb) hy
    have h₃ : z ∈ Subgroup.closure T := by
      rw [inv]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _ h₁ h₂)
    apply top_unique
    rw [← Core.generates hc,Subgroup.closure_le]
    intro t ht
    change (⟨t,ht⟩ : S).val ∈ Subgroup.closure T
    rcases all ⟨t,ht⟩ with e|e|e
    · rw [e]; exact ha
    · rw [e]; exact hb
    · rw [e,← Subgroup.zpowers_le,cz]
      exact Subgroup.zpowers_le.mpr h₃
  have conn := connected A gen
  have hxy : x*y*x*y*x*y=1 := by
    rw [inv,inv_pow,inv_eq_one] at cub
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using cub
  let K := kernelPair x y
  have comm := kernel_comm (pair.hex_normal hxy)
  by_cases inside : x ∈ K
  · have yi : y ∈ K := by simpa using K.mul_mem inside right_step
    have eq := pair.ambient conn K inside yi
    exact Core.path_of_comm hc vt (fun u v =>
      comm u (show u ∈ K by rw [eq];trivial) v (show v ∈ K by rw [eq];trivial))
  have normal : K.Normal := pair.kernel_normal conn
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have same : q x = q y := by
    have h : q (x*y⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have same' : q z = q x := by
    rw [inv,map_inv,map_mul,← same,← map_mul,cube_mul cx,map_inv,inv_inv]
  apply Core.path_of_transversal hc _ a comm
  apply cube_transversal hc cube K x inside
  intro s
  rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers]
  rcases all s with e|e|e
  · rw [e,ax]
  · rw [e,by',MonoidHom.map_zpowers,MonoidHom.map_zpowers,same]
  · rw [e,cz,MonoidHom.map_zpowers,MonoidHom.map_zpowers,same']


end
end Gillibert.General.Tri
end

section
/-! An obstruction to completing four triples of order-three directions. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two Gillibert.General.Tri
open scoped Classical
noncomputable section

variable {G : Type} [Group G]

theorem opposite_signs {x y u v : G} (cx : x^3 = 1)
    (hu : u = x ∨ u = x⁻¹) (hv : v = x*y ∨ v = (x*y)⁻¹)
    (hw : u*v = x*y⁻¹ ∨ u*v = (x*y⁻¹)⁻¹) : x*y = y*x := by
  have t (h : x*y⁻¹ = y) : x*y = y*x := by
    have e : x = y*y := calc x = (x*y⁻¹)*y := by group
                                      _ = _ := by rw [h]
    rw [e,mul_assoc]
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> rcases hw with eq|eq
  · have h := mul_left_cancel eq
    have e : u = y⁻¹*y⁻¹ := by simpa using congrArg (·*y⁻¹) h
    rw [e]
    group
  · rw [← mul_assoc,cube_mul cx,mul_inv_rev,inv_inv] at eq
    have e := congrArg (fun z => u*z*u) eq
    simpa [mul_assoc] using e.symm
  · rw [mul_inv_rev] at eq
    have e : u = 1 := by simpa using mul_left_cancel eq
    simp [e]
  · rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc] at eq
    exact t (mul_right_cancel eq)
  · rw [inv_mul_cancel_left] at eq
    exact t eq.symm
  · rw [inv_mul_cancel_left,mul_inv_rev,inv_inv] at eq
    have e : x = 1 := by simpa using eq.symm
    simp [e]
  · rw [mul_inv_rev] at eq
    have e := congrArg (fun z => x*z) eq
    change x*(x⁻¹*(y⁻¹*x⁻¹)) = x*(x*y⁻¹) at e
    rw [mul_inv_cancel_left,←mul_assoc,cube_mul cx] at e
    simpa [mul_inv_rev] using congrArg Inv.inv e
  · rw [mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc] at eq
    have h := mul_right_cancel eq
    have e : x⁻¹ = y*y := by simpa using congrArg (·*y) h
    have ex : x = (y*y)⁻¹ := inv_eq_iff_eq_inv.mp e
    rw [ex]
    group

variable {S : Set G} {a b c d : S}

def Relates (a b c : S) : Prop :=
  ∃ x ∈ Subgroup.zpowers (a:G), ∃ y ∈ Subgroup.zpowers (b:G),
    x ≠ 1 ∧ y ≠ 1 ∧ x*y ∈ Subgroup.zpowers (c:G) ∧ x*y ≠ 1

theorem relates_comm {x y : G} (a b c : S) (cx : x^3 = 1)
    (cz : (x*y)^3 = 1)
    (ax : Subgroup.zpowers (a:G) = Subgroup.zpowers x)
    (bz : Subgroup.zpowers (b:G) = Subgroup.zpowers (x*y))
    (cw : Subgroup.zpowers (c:G) = Subgroup.zpowers (x*y⁻¹))
    (cc : (c:G)^3 = 1) (h : Relates a b c) : x*y = y*x := by
  obtain ⟨u,hu,v,hv,nu,nv,hw,nw⟩ := h
  rw [ax] at hu
  rw [bz] at hv
  rw [cw] at hw
  have c3 : (x*y⁻¹)^3 = 1 := by
    have mem : x*y⁻¹ ∈ Subgroup.zpowers (c:G) := by rw [cw]; exact Subgroup.mem_zpowers _
    rcases mem_three cc mem with e|e|e
    · simp [e]
    · rw [e,cc]
    · rw [e,inv_pow,cc,inv_one]
  exact opposite_signs cx ((mem_three cx hu).resolve_left nu)
    ((mem_three cz hv).resolve_left nv) ((mem_three c3 hw).resolve_left nw)

end
end Gillibert.Mosaic
end

section
/-! An extension of the three-tag kernel argument in General.TriRelation. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two Gillibert.General.Tri
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} [Finite G]

theorem relations_path
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (cube : ∀ s : S, (s:G)^3 = 1)
    (a b c d : S) (ab : a ≠ b) (cover : ∀ s : S, s = a ∨ s = b ∨ s = c ∨ s = d)
    (abc : Relates a b c) (abd : Relates a b d)
    (acd : Relates a c d) (bcd : Relates b c d) :
    ∃ (i j : Vertex G S) (p : (gGraph G S).Walk i j), p.IsHamiltonian := by
  obtain ⟨x,hx,y,hy,nx,ny,hz,nz⟩ := abc
  obtain ⟨u,hu,v,hv,nu,nv,hw,nw⟩ := abd
  obtain ⟨ax,cx⟩ := generator (cube a) hx nx
  obtain ⟨by',cy⟩ := generator (cube b) hy ny
  obtain ⟨cz,cub⟩ := generator (cube c) hz nz
  obtain ⟨dw,_⟩ := generator (cube d) hw nw
  have tags (K : Subgroup G) (ha : (a:G) ∈ K) (hb : (b:G) ∈ K) :
      K = ⊤ := by
    have qa := Subgroup.zpowers_le.mpr ha
    have qb := Subgroup.zpowers_le.mpr hb
    apply top_unique
    rw [← Core.generates hc,Subgroup.closure_le]
    intro t ht
    change (⟨t,ht⟩ : S).val ∈ K
    rcases cover ⟨t,ht⟩ with e|e|e|e
    · rw [e]; exact ha
    · rw [e]; exact hb
    · rw [e,← Subgroup.zpowers_le,cz]
      exact Subgroup.zpowers_le.mpr (K.mul_mem (qa hx) (qb hy))
    · rw [e,← Subgroup.zpowers_le,dw]
      exact Subgroup.zpowers_le.mpr (K.mul_mem (qa hu) (qb hv))
  have nt : Nontrivial S := ⟨a,b,ab⟩
  by_cases com : x*y = y*x
  · let Q := ({x,y} : Set G)
    have comm : IsMulCommutative (Subgroup.closure Q) := by
      apply Subgroup.isMulCommutative_closure
      intro r hr s hs
      simp only [Q,Set.mem_insert_iff,Set.mem_singleton_iff] at hr hs
      rcases hr with rfl|rfl <;> rcases hs with rfl|rfl
      · rfl
      · exact com
      · exact com.symm
      · rfl
    have full : Subgroup.closure Q = ⊤ := by
      apply tags
      · rw [← Subgroup.zpowers_le,ax,Subgroup.zpowers_le]
        exact Subgroup.subset_closure (by simp [Q])
      · rw [← Subgroup.zpowers_le,by',Subgroup.zpowers_le]
        exact Subgroup.subset_closure (by simp [Q])
    exact Core.path_of_comm hc vt (fun r s => setLike_mul_comm
      (show r ∈ Subgroup.closure Q by rw [full]; trivial)
      (show s ∈ Subgroup.closure Q by rw [full]; trivial))
  have sameSign :
      Subgroup.zpowers (d:G) = Subgroup.zpowers (x*y) ∨
      Subgroup.zpowers (d:G) = Subgroup.zpowers (x⁻¹*y⁻¹) := by
    rw [ax] at hu
    rw [by'] at hv
    rcases (mem_three cx hu).resolve_left nu with rfl|rfl <;>
      rcases (mem_three cy hv).resolve_left nv with rfl|rfl
    · exact .inl dw
    · exact (com (relates_comm a c d cx cub ax cz dw (cube _) acd)).elim
    · have h1 : (v⁻¹)^3 = 1 := by rw [inv_pow,cy,inv_one]
      have h2 : (v⁻¹*x⁻¹)^3 = 1 := by rw [← mul_inv_rev,inv_pow,cub,inv_one]
      have h3 := relates_comm (x := v⁻¹) (y := x⁻¹) b c d h1 h2
        (by rw [by',Subgroup.zpowers_inv])
        (by rw [cz,← mul_inv_rev,Subgroup.zpowers_inv])
        (by rw [dw,← show Subgroup.zpowers ((x⁻¹*v)⁻¹) = Subgroup.zpowers (x⁻¹*v) from Subgroup.zpowers_inv,mul_inv_rev,inv_inv]) (cube _) bcd
      exact (com (by simpa [mul_inv_rev] using congrArg Inv.inv h3)).elim
    · exact .inr dw
  let T := ({(a : G),(b : G)} : Set G)
  let A : T := ⟨a,by simp [T]⟩
  let B : T := ⟨b,by simp [T]⟩
  have pair : Pair A B x y := by
    refine ⟨fun h => ab (Subtype.ext (congrArg (fun t : T => t.val) h)),?_,ax,by',cx,cy⟩
    intro t
    have e := t.property
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at e
    exact e.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h)
  have gen : Subgroup.closure T = ⊤ := tags _
    (Subgroup.subset_closure A.property) (Subgroup.subset_closure B.property)
  have conn := connected A gen
  have hxy : x*y*x*y*x*y=1 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using cub
  let K := kernelPair x y
  have comm := kernel_comm (pair.hex_normal hxy)
  by_cases inside : x ∈ K
  · have yi : y ∈ K := by simpa using K.mul_mem inside right_step
    have eq := pair.ambient conn K inside yi
    exact Core.path_of_comm hc vt (fun r s =>
      comm r (show r ∈ K by rw [eq];trivial) s (show s ∈ K by rw [eq];trivial))
  have normal : K.Normal := pair.kernel_normal conn
  let q := QuotientGroup.mk' K
  have ker : q.ker = K := QuotientGroup.ker_mk' _
  have same : q x = q y := by
    have h : q (x*y⁻¹) = 1 := MonoidHom.mem_ker.mp (by rw [ker]; exact left_step)
    rwa [map_mul,map_inv,mul_inv_eq_one] at h
  have cc : q (x*y) = (q x)⁻¹ := by rw [map_mul,← same,← map_mul,cube_mul cx,map_inv]
  have dd : q (x⁻¹*y⁻¹) = q x := by
    rw [map_mul,map_inv,map_inv,← same,← mul_inv_rev,← map_mul,cube_mul cx,map_inv,inv_inv]
  apply Core.path_of_transversal hc _ a comm
  apply cube_transversal hc cube K x inside
  intro s
  rw [← MonoidHom.map_zpowers,← MonoidHom.map_zpowers]
  rcases cover s with e|e|e|e
  · rw [e,ax]
  · rw [e,by',MonoidHom.map_zpowers,MonoidHom.map_zpowers,same]
  · rw [e,cz,MonoidHom.map_zpowers,MonoidHom.map_zpowers,cc,Subgroup.zpowers_inv]
  · rcases sameSign with eq|eq
    · rw [e,eq,MonoidHom.map_zpowers,MonoidHom.map_zpowers,cc,Subgroup.zpowers_inv]
    · rw [e,eq,MonoidHom.map_zpowers,MonoidHom.map_zpowers,dd]

end
end Gillibert.Mosaic
end

section
/-! Count cyclically ordered triangles by their first tag. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Equiv Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}
abbrev Triple (G : Type) [Group G] (S : Set G) := Vertex G S × Vertex G S × Vertex G S

def Cyclic (t : Triple G S) : Prop :=
  (gGraph G S).Adj t.1 t.2.1 ∧ (gGraph G S).Adj t.2.1 t.2.2 ∧ (gGraph G S).Adj t.2.2 t.1

def HasTags (a b c : S) (t : Triple G S) : Prop :=
  t.1.1 = a ∧ t.2.1.1 = b ∧ t.2.2.1 = c

variable [Fintype (Vertex G S)]

def triangles (G : Type) [Group G] (S : Set G) [Fintype (Vertex G S)] :=
  (univ : Finset (Triple G S)).filter Cyclic

@[simp] theorem mem_triangles {t : Triple G S} : t ∈ triangles G S ↔ Cyclic t := by
  simp [triangles]

def tagged (a b c : S) := (triangles G S).filter (HasTags a b c)
def anchored (a : S) := (triangles G S).filter (fun t => t.1.1 = a)

theorem spin (a b c : S) : (tagged a b c).card = (tagged b c a).card := by
  let e : Equiv.Perm (Triple G S) :=
    ⟨fun ⟨i,j,k⟩ => (j,k,i),fun ⟨i,j,k⟩ => (k,i,j),fun _ => rfl,fun _ => rfl⟩
  apply card_equiv e
  intro t
  simp only [tagged,mem_filter,mem_triangles,Cyclic,HasTags,e,Equiv.coe_fn_mk]
  tauto

theorem flip (a b c : S) : (tagged a b c).card = (tagged a c b).card := by
  let e : Equiv.Perm (Triple G S) := (Equiv.refl _).prodCongr (Equiv.prodComm _ _)
  apply card_equiv e
  intro t
  simp only [tagged,mem_filter,mem_triangles,Cyclic,HasTags,e,Equiv.prodCongr_apply,
    SimpleGraph.adj_comm]
  tauto

theorem anchor_count {a b c d : S}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d) :
    (anchored a).card = 2*((tagged a b c).card + (tagged a b d).card + (tagged a c d).card) := by
  have count : (anchored a).card = (tagged a b c).card + (tagged a c b).card +
      (tagged a b d).card + (tagged a d b).card + (tagged a c d).card + (tagged a d c).card := by
    have eq (p : Triple G S → Prop) [DecidablePred p] : ((triangles G S).filter p).card =
        ∑ t ∈ triangles G S, if p t then (1:ℕ) else 0 := by simp
    unfold anchored tagged
    simp only [eq,←sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    obtain ⟨h,g,j⟩ := mem_triangles.mp ht
    have h := h.1
    have g := g.1
    have j := j.1
    by_cases ha : t.1.1 = a
    · have h1 := (all t.2.1.1).resolve_left (by exact fun e => h (ha.trans e.symm))
      have h2 := (all t.2.2.1).resolve_left (by exact fun e => j (e.trans ha.symm))
      rcases h1 with h1|h1|h1 <;> rcases h2 with h2|h2|h2 <;>
        simp [HasTags,ha,h1,h2,bc,bd,cd,bc.symm,bd.symm,cd.symm] at g ⊢
    simp [HasTags,ha]
  rw [count,flip a c b,flip a d b,flip a d c]
  omega

variable [Finite G]

theorem anchor_uniform (vt : IsVertexTransitive (gGraph G S)) (a b : S) :
    (anchored a).card = (anchored b).card := by
  let fibre := fun i : Vertex G S => (triangles G S).filter (fun t => t.1 = i)
  have same (i j : Vertex G S) : (fibre i).card = (fibre j).card := by
    obtain ⟨e,rfl⟩ := vt i j
    apply card_equiv (e.toEquiv.prodCongr (e.toEquiv.prodCongr e.toEquiv))
    intro t
    simp [fibre,Cyclic,e.map_adj_iff]
  let n := (fibre (point a 1)).card
  have calcAnchor (s : S) : (anchored s).card = Nat.card (Cycles (s:G))*n := by
    let _ := Fintype.ofFinite (Cycles (s:G))
    have eq : anchored s = univ.biUnion (fun x : Cycles (s:G) => fibre ⟨s,x⟩) := by
      ext t
      simp only [anchored,mem_filter,mem_biUnion,mem_univ,true_and,fibre]
      constructor
      · rintro ⟨ht,h⟩
        subst s
        exact ⟨t.1.2,ht,rfl⟩
      · rintro ⟨x,ht,hx⟩
        exact ⟨ht,congrArg Sigma.fst hx⟩
    rw [eq,card_biUnion]
    · rw [Nat.card_eq_fintype_card,←card_univ,←smul_eq_mul,←sum_const]
      exact sum_congr rfl (fun x _ => same _ _)
    · intro x _ y _ ne
      apply disjoint_left.mpr
      intro t hx hy
      exact ne (sigma_mk_injective (β := fun s : S => Cycles (s:G))
        ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2))
  rw [calcAnchor,calcAnchor,General.equal_classes vt a b]

end
end Gillibert.Mosaic
end

section
/- A representative selection argument via uncrossing subspaces over F₂.
The labels may each have many possible linear constraints.  We choose one
per label, preserving an upper bound on the common nullity. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Space (V : Type) [AddCommGroup V] [Module Bit V] := Submodule Bit V

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V]
  (κ : E → I → Space V) (P : E → Set I)

/-- A label sees U if one of its possible constraints fails somewhere on U. -/
def seen (U : Space V) : Finset E :=
  univ.filter (fun e => ∃ i ∈ P e, ¬ U ≤ κ e i)

@[simp] theorem mem_seen {U : Space V} {e : E} :
    e ∈ seen κ P U ↔ ∃ i ∈ P e, ¬ U ≤ κ e i := by
  simp [seen]

theorem seen_mono {U W : Space V} (h : U ≤ W) : seen κ P U ⊆ seen κ P W := by
  intro e he
  obtain ⟨i,hi,hu⟩ := (mem_seen κ P).mp he
  exact (mem_seen κ P).mpr ⟨i,hi,fun hw => hu (h.trans hw)⟩

theorem seen_sup (U W : Space V) :
    seen κ P (U ⊔ W) = seen κ P U ∪ seen κ P W := by
  apply Subset.antisymm
  · intro e he
    obtain ⟨i,hi,h⟩ := (mem_seen κ P).mp he
    rw [sup_le_iff,not_and_or] at h
    exact mem_union.mpr (h.imp (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩)
      (fun a => (mem_seen κ P).mpr ⟨i,hi,a⟩))
  · exact union_subset (seen_mono κ P le_sup_left) (seen_mono κ P le_sup_right)

def Bound (m : ℕ) : Prop := ∀ U : Space V, finrank Bit U ≤ (seen κ P U).card + m
def Tight (m : ℕ) (U : Space V) : Prop := finrank Bit U = (seen κ P U).card + m

variable [Finite V]

/-- At equality the intersection sees every label seen by both inputs. -/
theorem uncross {m : ℕ} (h : Bound κ P m) {U W : Space V}
    (hu : Tight κ P m U) (hw : Tight κ P m W) :
    Tight κ P m (U ⊔ W) ∧ Tight κ P m (U ⊓ W) ∧
    seen κ P (U ⊓ W) = seen κ P U ∩ seen κ P W := by
  have bi : seen κ P (U ⊓ W) ⊆ seen κ P U ∩ seen κ P W :=
    subset_inter (seen_mono κ P inf_le_left) (seen_mono κ P inf_le_right)
  have a := h (U ⊔ W)
  have b := h (U ⊓ W)
  have c := card_le_card bi
  have d := card_union_add_card_inter (seen κ P U) (seen κ P W)
  have e := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← seen_sup] at d
  unfold Tight at *
  exact ⟨by omega,by omega,eq_of_subset_of_card_le bi (by omega)⟩

/-- It suffices to check a largest tight space for a worst possible deficit. -/
theorem bound_of_max (k : ℕ)
    (test : ∀ m U, Bound κ P m → Tight κ P m U →
      (∀ W, Tight κ P m W → W ≤ U) → m ≤ k) :
    Bound κ P k := by
  let d := fun U : Space V => finrank Bit U - (seen κ P U).card
  obtain ⟨U,hU⟩ := Finite.exists_max d
  let m := d U
  have hb : Bound κ P m := by
    intro W
    have := hU W
    change finrank Bit W - _ ≤ m at this
    omega
  by_cases hk : m ≤ k
  · exact fun W => le_trans (hb W) (Nat.add_le_add_left hk _)
  have hu : Tight κ P m U := by
    have e : m = finrank Bit U - (seen κ P U).card := rfl
    unfold Tight
    omega
  let T := {W : Space V // Tight κ P m W}
  have : Nonempty T := ⟨⟨U,hu⟩⟩
  obtain ⟨W,hw⟩ := Finite.exists_max (fun W : T => finrank Bit W.val)
  refine (hk (test m W.val hb W.property ?_)).elim
  intro A ha
  have hsup := (uncross κ P hb W.property ha).1
  have heq := Submodule.eq_of_le_of_finrank_le (le_sup_left : W.val ≤ W.val ⊔ A)
    (hw ⟨_,hsup⟩)
  exact le_sup_right.trans heq.ge

/-- Fix one label without spoiling the bound. -/
theorem fix_label {m : ℕ} (h : Bound κ P m) (e : E) (he : (P e).Nonempty) :
    ∃ i ∈ P e, Bound κ (Function.update P e {i}) m := by
  have hchoose : ∃ i ∈ P e, ∀ U, Tight κ P m U → e ∈ seen κ P U → ¬ U ≤ κ e i := by
    let T := {U : Space V // Tight κ P m U ∧ e ∈ seen κ P U}
    by_cases hT : Nonempty T
    · obtain ⟨W,hw⟩ := Finite.exists_min (fun W : T => finrank Bit W.val)
      obtain ⟨i,hi,hwi⟩ := (mem_seen κ P).mp W.property.2
      refine ⟨i,hi,?_⟩
      intro U hu hu' hle
      obtain ⟨_,ha,hb⟩ := uncross κ P h W.property.1 hu
      have hh : e ∈ seen κ P (W.val ⊓ U) := hb.symm ▸ mem_inter.mpr ⟨W.property.2,hu'⟩
      have heq := Submodule.eq_of_le_of_finrank_le (inf_le_left : W.val ⊓ U ≤ W.val)
        (hw ⟨_,ha,hh⟩)
      exact hwi (heq.ge.trans (inf_le_right.trans hle))
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,hi,fun U hu hu' => (hT ⟨⟨U,hu,hu'⟩⟩).elim⟩
  obtain ⟨i,hi,ht⟩ := hchoose
  refine ⟨i,hi,?_⟩
  intro U
  let R := seen κ (Function.update P e {i}) U
  have embed : ∀ a ∈ seen κ P U, a ≠ e → a ∈ R := by
    intro a ha hne
    unfold R
    rw [mem_seen,Function.update_of_ne hne]
    exact (mem_seen κ P).mp ha
  have bound := h U
  by_cases htight : Tight κ P m U
  · have sub : seen κ P U ⊆ R := by
      intro a ha
      by_cases hae : a = e
      · subst a
        unfold R
        rw [mem_seen,Function.update_self]
        exact ⟨i,rfl,ht U htight ha⟩
      · exact embed a ha hae
    exact le_trans bound (Nat.add_le_add_right (card_le_card sub) m)
  · have sub : seen κ P U ⊆ insert e R := by
      intro a ha
      rw [mem_insert]
      exact or_iff_not_imp_left.mpr (embed a ha)
    have hle := (card_le_card sub).trans (card_insert_le e R)
    unfold Tight at htight
    change finrank Bit U ≤ R.card + m
    omega

theorem select {m : ℕ} (h : Bound κ P m) (hne : ∀ e, (P e).Nonempty) :
    ∃ i : E → I, (∀ e, i e ∈ P e) ∧ finrank Bit (↥(⨅ e, κ e (i e) : Space V)) ≤ m := by
  have step : ∀ F : Finset E, ∃ Q : E → Set I,
      Bound κ Q m ∧ (∀ e, Q e ⊆ P e) ∧ (∀ e, (Q e).Nonempty) ∧
      ∀ e ∈ F, ∃ i, Q e = {i} := by
    intro F
    induction F using Finset.induction_on with
    | empty => exact ⟨P,h,fun _ => Set.Subset.rfl,hne,by simp⟩
    | @insert e F hmem ih =>
      obtain ⟨R,hr,hrs,hrn,hrf⟩ := ih
      obtain ⟨i,hi,hb⟩ := fix_label κ R hr e (hrn e)
      refine ⟨Function.update R e {i},hb,?_,?_,?_⟩
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_subset_iff.mpr (hrs e hi)
        · rw [Function.update_of_ne ha]
          exact hrs a
      · intro a
        by_cases ha : a = e
        · subst a
          rw [Function.update_self]
          exact Set.singleton_nonempty _
        · rw [Function.update_of_ne ha]
          exact hrn a
      · intro a ha
        rcases mem_insert.mp ha with rfl|ha
        · exact ⟨i,Function.update_self _ _ _⟩
        · have hne' : a ≠ e := fun h' => hmem (h' ▸ ha)
          rw [Function.update_of_ne hne']
          exact hrf a ha
  obtain ⟨Q,hb,hs,_,hf⟩ := step univ
  choose i hi using fun e => hf e (mem_univ _)
  refine ⟨i,fun e => hs e (by rw [hi]; exact rfl),?_⟩
  have empty : seen κ Q (⨅ e, κ e (i e)) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨j,hj,hne'⟩ := (mem_seen κ Q).mp he
    rw [hi,Set.mem_singleton_iff] at hj
    exact hne' (hj.symm ▸ iInf_le _ e)
  simpa only [empty,card_empty,zero_add] using hb (⨅ e, κ e (i e))

end
end Gillibert.Clique
end

section
/- A representative is an edge between two points sharing a label,
chosen for one of two independent colors. We allow a loop. -/
namespace Gillibert.Clique
open scoped Classical
open Module Finset
noncomputable section

abbrev ChoiceEdge (A : Type) := Bool × A × A
abbrev Signals (A : Type) := A → Bool → Bit

variable {A E : Type}

def kernels (_ : E) (i : ChoiceEdge A) : Space (Signals A) where
  carrier := {f | f i.2.1 i.1 = f i.2.2 i.1}
  add_mem' := by
    intro f g hf hg
    change f _ _ + g _ _ = f _ _ + g _ _
    exact congrArg₂ (· + ·) hf hg
  zero_mem' := rfl
  smul_mem' := by
    intro c f hf
    exact congrArg (c • ·) (show f i.2.1 i.1 = f i.2.2 i.1 from hf)

def admissible (H : E → A → Prop) (e : E) : Set (ChoiceEdge A) :=
  {i | H e i.2.1 ∧ H e i.2.2}

/-- A cut cannot avoid every chosen representative. -/
def Linked (l r : E → A) : Prop :=
  ∀ f : A → Bit, (∀ e, f (l e) = f (r e)) → ∀ x y, f x = f y

def Balanced [Fintype E] (l r : E → A) : Prop :=
  ∀ f : A → Bit, ∑ e, (f (l e) + f (r e)) = 0

def LinkedBy (c : E → Bool) (l r : E → A) (b : Bool) : Prop :=
  ∀ f : A → Bit, (∀ e, c e = b → f (l e) = f (r e)) → ∀ x y, f x = f y

theorem linked_of_dim [Finite A] [Nonempty A] (p : E → ChoiceEdge A)
    (h : finrank Bit (↥(⨅ e, kernels e (p e) : Space (Signals A))) ≤ 2) (b : Bool) :
    LinkedBy (fun e => (p e).1) (fun e => (p e).2.1) (fun e => (p e).2.2) b := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  have dim : finrank Bit k.range = 2 := by
    rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  have sub : k.range ≤ ⨅ e, kernels e (p e) := by
    apply le_iInf
    rintro e _ ⟨f,rfl⟩
    exact rfl
  have eq := Submodule.eq_of_le_of_finrank_le sub (h.trans dim.ge)
  intro f hf x y
  let g : Signals A := fun a i => if i = b then f a else 0
  have hg : g ∈ ⨅ e, kernels e (p e) := by
    rw [Submodule.mem_iInf]
    intro e
    change g (p e).2.1 (p e).1 = g (p e).2.2 (p e).1
    by_cases hbe : (p e).1 = b
    · simp [g,hbe,hf e hbe]
    · simp [g,hbe]
  obtain ⟨a,ha⟩ := eq.ge hg
  have he : g x b = g y b := by rw [← ha]; rfl
  simpa [g] using he

theorem bit_add (a : Bit) : a + a = 0 := by
  exact (by decide : ∀ a : Bit, a + a = 0) a

theorem bit_nonzero (a : Bit) (ha : a ≠ 0) : a = 1 := by
  exact (by decide : ∀ a : Bit, a ≠ 0 → a = 1) a ha

variable [Fintype E]

/-- Every linear combination of endpoint sums lies in the span of those
from any one connected color. The separation argument works in the full
space of functions, so no choice of basis is required. -/
theorem parity_correction (c : E → Bool) (l r : E → A)
    (h : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ g : A → Bit,
      ∑ e, ((if c e then 0 else (g (l e) + g (r e))) +
        a e * (if c e then (g (l e) + g (r e)) else 0)) = 0 := by
  let R : A → (A → Bit) → Bit := fun x g => g x
  let u := fun e => if c e then 0 else R (l e) + R (r e)
  let t := fun e => if c e then R (l e) + R (r e) else 0
  let m := ∑ e, u e
  let L : (E → Bit) →ₗ[Bit] ((A → Bit) → Bit) :=
    { toFun := fun a => ∑ e, a e • t e
      map_add' := by intro a d; simp [add_smul,Finset.sum_add_distrib]
      map_smul' := by intro x a; simp [Finset.smul_sum,mul_smul] }
  have ht : ∀ e, t e ∈ L.range := by
    intro e
    refine ⟨Pi.single e 1,?_⟩
    change ∑ j, (Pi.single e (1 : Bit) : E → Bit) j • t j = t e
    simp [Pi.single_apply,ite_smul]
  have hm : -m ∈ L.range := by
    by_contra hn
    obtain ⟨f,hf,hfn⟩ := LinearMap.exists_extend_of_notMem
      (0 : L.range →ₗ[Bit] Bit) hn 1
    have hf' : ∀ e, f (t e) = 0 := by
      intro e
      exact LinearMap.congr_fun hf ⟨t e,ht e⟩
    have hf'' : ∀ x y, f (R x) = f (R y) := by
      apply h (fun x => f (R x))
      intro e he
      have hh := hf' e
      simp only [t,he,if_true,map_add] at hh
      exact add_right_cancel (hh.trans (bit_add _).symm)
    have hfu : ∀ e, f (u e) = 0 := by
      intro e
      by_cases he : c e = true
      · simp [u,he]
      · simp [u,he,hf'' (l e) (r e),bit_add]
    simp [m,hfu] at hfn
  obtain ⟨a,ha⟩ := hm
  refine ⟨a,?_⟩
  have heq : m + L a = 0 := by rw [ha,add_neg_cancel]
  intro g
  have he := congrFun heq g
  change (∑ e, u e) g + (∑ e, a e • t e) g = 0 at he
  rw [Finset.sum_add_distrib]
  simpa [Finset.sum_apply,u,t,R,ite_apply,mul_add] using he

theorem corrected (c : E → Bool) (l r : E → A)
    (h0 : LinkedBy c l r false) (h1 : LinkedBy c l r true) :
    ∃ r' : E → A, Linked l r' ∧ Balanced l r' ∧ ∀ e, r' e = l e ∨ r' e = r e := by
  obtain ⟨a,ha⟩ := parity_correction c l r h1
  let r' := fun e => if c e ∧ a e = 0 then l e else r e
  refine ⟨r',?_,?_,?_⟩
  · intro f hf
    apply h0 f
    intro e he
    simpa [r',he] using hf e
  · intro f
    rw [← ha f]
    apply Finset.sum_congr rfl
    intro e _
    by_cases he : c e = true
    · by_cases hz : a e = 0
      · simp [r',he,hz,bit_add]
      · simp [r',he,bit_nonzero _ hz]
    · simp [r',he]
  · intro e
    unfold r'
    split <;> simp

theorem representatives [Finite A] [Nonempty A] (H : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2) :
    ∃ l r : E → A, Linked l r ∧ Balanced l r ∧ ∀ e, H e (l e) ∧ H e (r e) := by
  have hne : ∀ e, (admissible H e).Nonempty := by
    intro e
    obtain ⟨x,hx⟩ := hn e
    exact ⟨(false,x,x),hx,hx⟩
  obtain ⟨p,hp,hd⟩ := select kernels _ hb hne
  obtain ⟨r,hl,hr,he⟩ := corrected _ _ _ (linked_of_dim p hd false) (linked_of_dim p hd true)
  refine ⟨_,r,hl,hr,?_⟩
  intro e
  exact ⟨(hp e).1,(he e).elim (fun h => h.symm ▸ (hp e).1) (fun h => h.symm ▸ (hp e).2)⟩

end
end Gillibert.Clique
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype A]

def shades (U : Space (Signals A)) (i : Bool) (x : A) : U → Bit :=
  fun f => f.val x i

def classes {D : Type} (p : A → D) := (univ.image p).card

theorem classes_pos [Nonempty A] {D : Type} (p : A → D) : 0 < classes p :=
  card_pos.mpr (univ_nonempty.image _)

theorem classes_le {D : Type} (p : A → D) : classes p ≤ Fintype.card A :=
  card_image_le.trans (le_of_eq card_univ)

def fullShade (U : Space (Signals A)) (x : A) : Bool → U → Bit :=
  fun i => shades U i x

theorem dim_estimate {B C : Type} (U : Space (Signals A)) (p : A → B) (q : A → C)
    (hp : ∀ x y, p x = p y → shades U false x = shades U false y)
    (hq : ∀ x y, q x = q y → shades U true x = shades U true y) :
    finrank Bit U ≤ classes p + classes q := by
  let X := (univ.image p)
  let Y := (univ.image q)
  have ex (i : X) : ∃ x, p x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  have ey (i : Y) : ∃ x, q x = i.val := (mem_image.mp i.property).imp fun _ h => h.2
  choose x hx using ex
  choose y hy using ey
  let T : U →ₗ[Bit] (↥X → Bit) × (↥Y → Bit) :=
    { toFun := fun f => (fun i => f.val (x i) false,fun i => f.val (y i) true)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective T := by
    intro f g h
    apply Subtype.ext
    funext a i
    cases i
    · let j : X := ⟨p a, mem_image_of_mem p (mem_univ _)⟩
      change shades U false a f = shades U false a g
      rw [← hp (x j) a (hx j)]
      exact congrFun (congrArg Prod.fst h) j
    · let j : Y := ⟨q a, mem_image_of_mem q (mem_univ _)⟩
      change shades U true a f = shades U true a g
      rw [← hq (y j) a (hy j)]
      exact congrFun (congrArg Prod.snd h) j
  have h := T.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,
    Fintype.card_coe,Fintype.card_coe] at h

theorem full_dim (U : Space (Signals A)) : finrank Bit U ≤ 2 * classes (fullShade U) := by
  rw [two_mul]
  exact dim_estimate U _ _ (fun _ _ h => congrFun h false) (fun _ _ h => congrFun h true)

variable (l r : E → A)

def offer (F : E → Prop) (e : E) : Set (ChoiceEdge A) :=
  {u | u.2.1 = l e ∧ u.2.2 = r e ∧ (F e → u.1 = true)}

omit [Fintype A] in
theorem visible [Fintype E] {U : Space (Signals A)} {e : E} (F : E → Prop) (i : Bool)
    (hi : F e → i = true) (h : shades U i (l e) ≠ shades U i (r e)) :
    e ∈ seen kernels (offer l r F) U := by
  refine (mem_seen _ _).mpr ⟨(i,l e,r e),⟨rfl,rfl,hi⟩,?_⟩
  intro sub
  exact h (funext fun f => sub f.property)

theorem split_colors [Fintype E] [Nonempty A] (F : E → Prop)
    (bd : Bound kernels (offer l r F) 2) :
    ∃ c : E → Bool, (∀ e, F e → c e = true) ∧ ∀ i, LinkedBy c l r i := by
  obtain ⟨p,hp,hd⟩ := select _ _ bd (fun e => ⟨(true,l e,r e),rfl,rfl,fun _ => rfl⟩)
  refine ⟨fun e => (p e).1,fun e => (hp e).2.2,?_⟩
  have h := linked_of_dim p hd
  rw [show (fun e => (p e).2.1) = l from funext fun e => (hp e).1,
    show (fun e => (p e).2.2) = r from funext fun e => (hp e).2.1] at h
  exact h

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

def cross {B : Type} (p : A → B) : Finset E :=
  univ.filter (fun e => p (l e) ≠ p (r e))

def boundary (s : Finset A) : Finset E :=
  univ.filter (fun e => ¬(l e ∈ s ↔ r e ∈ s))

def sites (a : A) : Finset E := univ.filter (fun e => l e = a ∨ r e = a)

@[simp] theorem mem_cross {B : Type} {p : A → B} {e : E} :
    e ∈ cross l r p ↔ p (l e) ≠ p (r e) := by simp [cross]

@[simp] theorem mem_boundary {s : Finset A} {e : E} :
    e ∈ boundary l r s ↔ ¬ (l e ∈ s ↔ r e ∈ s) := by simp [boundary]

@[simp] theorem mem_sites {a : A} {e : E} :
    e ∈ sites l r a ↔ l e = a ∨ r e = a := by simp [sites]

variable [Fintype A]

def Proper (s : Finset A) := s.Nonempty ∧ sᶜ.Nonempty
def Tough (d : ℕ) := ∀ s : Finset A, Proper s → d ≤ (boundary l r s).card

theorem fiber_proper {B : Type} {p : A → B} (hp : 2 ≤ classes p) {b : B}
    (hb : b ∈ univ.image p) : Proper (univ.filter fun a => p a = b) := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp hb
  refine ⟨⟨x,by simp⟩,?_⟩
  by_contra hn
  have t : univ.image p ⊆ {p x} := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    by_contra bad
    exact hn ⟨y,by simpa using bad⟩
  have := card_le_card t
  rw [card_singleton] at this
  unfold classes at hp
  omega

theorem total_cross {B : Type} (p : A → B) :
    ∑ i ∈ univ.image p, (boundary l r (univ.filter fun a => p a = i)).card =
    2 * (cross l r p).card := by
  let T := univ.image p
  let link (i : B) (e : E) := if ¬(p (l e) = i ↔ p (r e) = i) then 1 else 0
  have each (e : E) : ∑ i ∈ T, link i e =
      if p (l e) ≠ p (r e) then 2 else 0 := by
    by_cases h : p (l e) = p (r e)
    · simp [link,h]
    have hl := mem_image_of_mem p (mem_univ (l e))
    have hr := mem_image_of_mem p (mem_univ (r e))
    have hlink (i : B) : link i e =
        (if p (l e) = i then 1 else 0) + (if p (r e) = i then 1 else 0) := by
      unfold link
      split_ifs <;> grind
    simp_rw [hlink]
    simp [sum_add_distrib,T,h,hl,hr]
  calc
    _ = ∑ i ∈ T, ∑ e, link i e := by
      simp only [boundary,link,sum_boole,T,mem_filter,mem_univ,true_and,Nat.cast_id]
    _ = ∑ e, if p (l e) ≠ p (r e) then 2 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun e _ => each e
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl

theorem cross_bound {d : ℕ} (ht : Tough l r d) {B : Type} (p : A → B)
    (hp : 2 ≤ classes p) : d * classes p ≤ 2 * (cross l r p).card := by
  rw [← total_cross]
  have h := sum_le_sum (s := univ.image p) (f := fun _ => d)
    (fun _ hi => ht _ (fiber_proper hp hi))
  rw [sum_const,nsmul_eq_mul,mul_comm] at h
  exact h

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

abbrev Four := Bool × Bool
abbrev Mask := Four → Bool

def socket (b : Bool) (x y : Bool) : Four := if b then (y,x) else (x,y)

def pairCost (p : Mask) (b x : Bool) : ℕ :=
  if p (socket b x false) = p (socket b x true) then 0 else 1

def bits (p : Mask) : ℕ :=
  (p (false,false)).toNat + (p (false,true)).toNat + (p (true,false)).toNat +
  (p (true,true)).toNat

def fee (b : Option Bool) (p : Mask) : ℕ :=
  match b with
  | none => min (bits p) (4 - bits p)
  | some i => pairCost p i false + pairCost p i true

def table (a b c d : Bool) : Mask := fun i =>
  if i.1 then (if i.2 then d else c) else (if i.2 then b else a)

theorem tabulate (p : Mask) : ∃ a b c d, p = table a b c d := by
  refine ⟨p (false,false),p (false,true),p (true,false),p (true,true),?_⟩
  funext i
  rcases i with ⟨_|_,_|_⟩ <;> rfl

theorem fee_basic (p : Mask) (i : Bool) :
    (fee (some i) p = fee none p ∨ fee (some i) p + 2 = fee none p) ∧
    fee none p % 2 = bits p % 2 := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  revert a b c d i
  decide

theorem fee_sub (o : Option Bool) (p q : Mask) :
    fee o (fun i => p i && q i) + fee o (fun i => p i || q i) ≤ fee o p + fee o q := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  obtain ⟨e,f,g,h,rfl⟩ := tabulate q
  revert o a b c d e f g h
  decide

theorem fee_strict (p q : Mask)
    (hp : fee (some false) p + 2 = fee none p)
    (hq : fee (some true) q + 2 = fee none q) :
    fee none (fun i => p i && q i) + fee none (fun i => p i || q i) <
      fee none p + fee none q ∧
    0 < bits (fun i => p i && q i) ∧ bits (fun i => p i || q i) < 4 := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  obtain ⟨e,f,g,h,rfl⟩ := tabulate q
  revert a b c d e f g h
  decide

theorem bits_sum (p : Mask) : bits p = ∑ i, (p i).toNat := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,bits]
  omega

theorem fee_zero (p : Mask) : fee none p = 0 ↔ (∀ i, p i = p (false,false)) := by
  obtain ⟨a,b,c,d,rfl⟩ := tabulate p
  revert a b c d
  decide

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D : Type} [Fintype Z] (d : Z → Four → D)

def mask (s : Finset D) (z : Z) : Mask := fun i => decide (d z i ∈ s)

def bill (o : Z → Option Bool) (s : Finset D) := ∑ z, fee (o z) (mask d s z)

omit [Fintype Z] in
theorem mask_and (s t : Finset D) (z : Z) :
    mask d (s ∩ t) z = fun i => mask d s z i && mask d t z i := by
  ext i; simp [mask]

omit [Fintype Z] in
theorem mask_or (s t : Finset D) (z : Z) :
    mask d (s ∪ t) z = fun i => mask d s z i || mask d t z i := by
  ext i; simp [mask]

theorem bill_sub (o : Z → Option Bool) (s t : Finset D) :
    bill d o (s ∩ t) + bill d o (s ∪ t) ≤ bill d o s + bill d o t := by
  unfold bill
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [mask_and, mask_or]
  exact fee_sub _ _ _

def assign (o : Z → Option Bool) (x : Z) (a : Bool) :=
  fun z => if z = x then some a else o z

theorem bill_change (o : Z → Option Bool) (x : Z) (hx : o x = none) (a : Bool) (s : Finset D) :
    bill d (assign o x a) s + fee none (mask d s x) =
    bill d o s + fee (some a) (mask d s x) := by
  let R := univ.erase x
  have he : ∑ z ∈ R, fee (assign o x a z) (mask d s z) =
      ∑ z ∈ R, fee (o z) (mask d s z) := by
    refine sum_congr rfl fun z hz => ?_
    simp [assign,(mem_erase.mp hz).1]
  unfold bill
  rw [← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ (fun z => fee (o z) (mask d s z)) (mem_univ x)]
  simp only [R] at he
  rw [he,hx,show assign o x a x = some a by simp [assign]]
  omega

variable [Fintype D]

def Sound (k : ℕ) (o : Z → Option Bool) :=
  ∀ s : Finset D, Proper s → k ≤ bill d o s ∧ Even (bill d o s)

theorem obstruction {k : ℕ} (even : Even k) {o : Z → Option Bool} (ok : Sound d k o)
    (x : Z) (hx : o x = none) (a : Bool) (bad : ¬Sound d k (assign o x a)) :
    ∃ s : Finset D, Proper s ∧ bill d o s = k ∧
      fee (some a) (mask d s x) + 2 = fee none (mask d s x) := by
  unfold Sound at bad
  push Not at bad
  obtain ⟨s,hs,n⟩ := bad
  have h := bill_change d o x hx a s
  obtain ⟨lower,par⟩ := ok s hs
  have hh := (fee_basic (mask d s x) a).1
  refine ⟨s,hs,?_⟩
  simp only [Nat.even_iff] at par even n
  omega

theorem one_split {k : ℕ} (even : Even k) {o : Z → Option Bool} (ok : Sound d k o)
    (x : Z) (hx : o x = none) : ∃ a : Bool, Sound d k (assign o x a) := by
  by_contra! h
  obtain ⟨s,hs,se,sf⟩ := obstruction d even ok x hx false (h false)
  obtain ⟨t,ht,te,tf⟩ := obstruction d even ok x hx true (h true)
  obtain ⟨strict,nem,prt⟩ := fee_strict _ _ sf tf
  rw [← mask_and] at nem
  rw [← mask_or] at prt
  have p : Proper (s ∩ t) := by
    refine ⟨?_,hs.2.mono (compl_le_compl inter_subset_left)⟩
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad] at nem
    simp [bits,mask] at nem
  have q : Proper (s ∪ t) := by
    refine ⟨hs.1.mono subset_union_left,?_⟩
    by_contra bad
    have hu : s ∪ t = univ := by
      ext w
      exact iff_of_true (by by_contra h; exact bad ⟨w,mem_compl.mpr h⟩) (mem_univ _)
    rw [hu] at prt
    simp [bits,mask] at prt
  have lt : bill d o (s ∩ t) + bill d o (s ∪ t) < bill d o s + bill d o t := by
    unfold bill
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro z _
      rw [mask_and,mask_or]
      exact fee_sub _ _ _
    · refine ⟨x,mem_univ _,?_⟩
      rw [mask_and,mask_or,hx]
      exact strict
  have := (ok _ p).1
  have := (ok _ q).1
  omega


theorem finish_split {k : ℕ} (even : Even k) (start : Sound d k (fun _ => none)) :
    ∃ b : Z → Bool, Sound d k (fun z => some (b z)) := by
  have step (S : Finset Z) : ∃ o : Z → Option Bool, Sound d k o ∧ ∀ z ∈ S, o z ≠ none := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,start,by simp⟩
    | @insert x S hx ih =>
      obtain ⟨o,good,h⟩ := ih
      by_cases h0 : o x = none
      · obtain ⟨a,hs⟩ := one_split d even good x h0
        refine ⟨_,hs,fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · simp [assign]
        · simp [assign,ne_of_mem_of_not_mem hz hx,h z hz]
      · refine ⟨o,good,fun z hz => ?_⟩
        rcases mem_insert.mp hz with rfl|hz
        · exact h0
        · exact h _ hz
  obtain ⟨o,ok,h⟩ := step univ
  have e : ∀ z, ∃ b, some b = o z := by
    intro z
    cases hz : o z with
    | none => exact (h z (mem_univ _) hz).elim
    | some b => exact ⟨_,rfl⟩
  choose b hb using e
  exact ⟨b,by rwa [show (fun z => some (b z)) = o from funext hb]⟩

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A : Type} [Fintype A]

def Wide (m : ℕ) (s : Finset A) := m ≤ s.card ∧ m ≤ sᶜ.card

theorem wide_one {s : Finset A} : Wide 1 s ↔ Proper s := by
  simp [Wide, Proper, ← card_pos]

structure CutRule (w : Finset A → ℕ) : Prop where
  sym : ∀ s, w sᶜ = w s
  sub : ∀ s t, w (s ∩ t) + w (s ∪ t) ≤ w s + w t

structure Minimal (w : Finset A → ℕ) (m : ℕ) (s : Finset A) : Prop where
  good : Wide m s
  cost : ∀ t, Wide m t → w s ≤ w t
  size : ∀ t, Wide m t → w t ≤ w s → s.card ≤ t.card

variable {m : ℕ} {w : Finset A → ℕ} {s t : Finset A}

theorem minimal_exists (w : Finset A → ℕ) (h : Wide m s) : ∃ t, Minimal w m t := by
  let T := univ.filter (Wide (A := A) m)
  have he : T.Nonempty := ⟨s,by simp [T,h]⟩
  obtain ⟨u,hu,low⟩ := T.exists_min_image w he
  let W := T.filter (fun t => w t ≤ w u)
  have hh : W.Nonempty := ⟨u,by simp [W,hu]⟩
  obtain ⟨v,hv,small⟩ := W.exists_min_image card hh
  obtain ⟨vt,vu⟩ := mem_filter.mp hv
  refine ⟨v,(mem_filter.mp vt).2,fun t ht => vu.trans (low t ?_),fun t ht hh' => small t ?_⟩
  · exact mem_filter.mpr ⟨mem_univ _,ht⟩
  · exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht⟩,hh'.trans vu⟩

theorem Minimal.half (h : Minimal w m s) (c : CutRule w) : 2*s.card ≤ Fintype.card A := by
  have he := h.size sᶜ ⟨h.good.2,by simpa using h.good.1⟩ (c.sym _).le
  rw [card_compl] at he
  omega

theorem Minimal.disjoint (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (ht : t.card = s.card) (wt : w t = w s) (ne : s ≠ t) : Disjoint s t := by
  have half := h.half c
  have ci := card_union_add_card_inter s t
  by_cases hi : m ≤ (s ∩ t).card
  · exfalso
    have wi : Wide m (s ∩ t) := ⟨hi,h.good.2.trans (card_le_card (compl_le_compl inter_subset_left))⟩
    have wu : Wide m (s ∪ t) := by
      unfold Wide
      rw [card_compl]
      have := h.good.1
      have := card_le_card (show s ⊆ s ∪ t from subset_union_left)
      omega
    have su := c.sub s t
    have lo := h.cost _ wu
    have sm := h.size _ wi (by omega)
    have hl := eq_of_subset_of_card_le inter_subset_left sm
    have hr := eq_of_subset_of_card_le inter_subset_right (ht.le.trans sm)
    exact ne (hl.symm.trans hr)
  · have cl := card_sdiff_add_card_inter s t
    have cr := card_sdiff_add_card_inter t s
    rw [inter_comm t s] at cr
    have wl : Wide m (s \ t) := by unfold Wide; rw [card_compl]; omega
    have wr : Wide m (t \ s) := by unfold Wide; rw [card_compl]; omega
    have su := c.sub s tᶜ
    have eq : (s ∪ tᶜ)ᶜ = t \ s := by ext a; simp [and_comm]
    rw [← sdiff_eq_inter_compl,← c.sym (s ∪ tᶜ),eq,c.sym t] at su
    have lo := h.cost _ wr
    have sm := h.size _ wl (by omega)
    exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))


def pieces (w : Finset A → ℕ) (s : Finset A) (P : Finset A → Prop) : Finset (Finset A) :=
  univ.filter (fun t => t.card = s.card ∧ w t = w s ∧ P t)

omit [Fintype A] in
theorem wide_of_image {A' : Type} [Fintype A'] (g : Equiv.Perm A') (s' : Finset A') :
    Wide m (s'.image g) ↔ Wide m s' := by
  simp [Wide,card_compl,card_image_of_injective _ g.injective]

theorem Minimal.copy (h : Minimal w m s) (ht : t.card = s.card) (wt : w t = w s) :
    Minimal w m t where
  good := by simpa [Wide,card_compl,ht] using h.good
  cost := fun u hu => wt.le.trans (h.cost u hu)
  size := fun u hu hh => ht.le.trans (h.size u hu (hh.trans wt.le))

variable {P : Finset A → Prop}

theorem mem_pieces : t ∈ pieces w s P ↔ t.card = s.card ∧ w t = w s ∧ P t := by simp [pieces]

theorem Minimal.partition (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (P : Finset A → Prop) :
    (↑(pieces w s P) : Set (Finset A)).PairwiseDisjoint id := by
  intro t ht u hu ne
  obtain ⟨ta,tb,_⟩ := mem_pieces.mp ht
  obtain ⟨ua,ub,_⟩ := mem_pieces.mp hu
  exact (h.copy ta tb).disjoint c (by omega) (ua.trans ta.symm) (ub.trans tb.symm) ne

theorem piece_count (h : Minimal w m s) (c : CutRule w) (big : 2*m ≤ s.card+1)
    (cover : ∀ a, ∃ t ∈ pieces w s P, a ∈ t) :
    (pieces w s P).card * s.card = Fintype.card A := by
  have eq : (pieces w s P).biUnion id = univ := eq_univ_of_forall (fun a =>
    mem_biUnion.mpr (cover a))
  have e := card_biUnion (h.partition c big P)
  rw [eq,card_univ] at e
  have f : ∑ t ∈ pieces w s P, (id t).card = ∑ _t ∈ pieces w s P, s.card := by
    exact sum_congr rfl fun t ht => (mem_pieces.mp ht).1
  rw [f,sum_const,smul_eq_mul] at e
  exact e.symm

omit [Fintype A] in
theorem in_image (g : Equiv.Perm A) (s : Finset A) (a : A) :
    g a ∈ s.image g ↔ a ∈ s := by
  constructor
  · intro h
    obtain ⟨b,hb,e⟩ := mem_image.mp h
    exact g.injective e ▸ hb
  · exact mem_image_of_mem _


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D : Type} (d : Z → Four → D)

def Moves (g : Equiv.Perm D) (v : Equiv.Perm Z) : Prop :=
  ∀ z, ∃ i : Equiv.Perm Four, ∀ j, d (v z) (i j) = g (d z j)

structure SymmetricPorts : Prop where
  blocks : ∀ a b, ∃ g v, Moves d g v ∧ g a = b
  points : ∀ x y, ∃ g v, Moves d g v ∧ v x = y
  joins : ∀ f : D → Bit, (∀ z i j, f (d z i) = f (d z j)) → ∀ a b, f a = f b

def tally (s : Finset D) (z : Z) := bits (mask d s z)
def tax (s : Finset D) (z : Z) := fee none (mask d s z)

theorem tally_sum (s : Finset D) (z : Z) :
    tally d s z = ∑ i, if d z i ∈ s then 1 else 0 := by
  rw [tally,bits_sum]
  exact sum_congr rfl fun i _ => by by_cases h : d z i ∈ s <;> simp [mask,h]

theorem tally_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) (z : Z) : tally d (s.image g) (v z) = tally d s z := by
  obtain ⟨i,hi⟩ := h z
  rw [tally_sum,tally_sum,← Equiv.sum_comp i (fun j => if d (v z) j ∈ s.image g then 1 else (0 : ℕ))]
  exact sum_congr rfl fun j _ => by simp only [hi,in_image]

theorem tax_tally (s : Finset D) (z : Z) :
    tax d s z = min (tally d s z) (4 - tally d s z) := rfl

theorem tax_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) (z : Z) : tax d (s.image g) (v z) = tax d s z := by
  rw [tax_tally,tax_tally,tally_move d h]

theorem tax_pos {s : Finset D} {z : Z} {i j : Four}
    (hi : d z i ∈ s) (hj : d z j ∉ s) : 1 ≤ tax d s z := by
  refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
  have e := (fee_zero (mask d s z)).mp h
  have hh := (e i).trans (e j).symm
  simp [mask,hi,hj] at hh

variable [Fintype Z]

def total (s : Finset D) := ∑ z, tax d s z

theorem total_move {g : Equiv.Perm D} {v : Equiv.Perm Z} (h : Moves d g v)
    (s : Finset D) : total d (s.image g) = total d s := by
  unfold total
  rw [← Equiv.sum_comp v (tax d (s.image g))]
  exact sum_congr rfl fun z _ => tax_move d h s z

theorem constant_single (h : SymmetricPorts d) (a b : D) : total d {a} = total d {b} := by
  obtain ⟨g,v,x,rfl⟩ := h.blocks a b
  simpa using (total_move d x {a}).symm

omit [Fintype Z] in
theorem tally_expand (s : Finset D) (z : Z) :
    tally d s z = ∑ a ∈ s, tally d {a} z := by
  simp_rw [tally_sum]
  rw [sum_comm (s := s)]
  apply sum_congr rfl
  intro i _
  simp [eq_comm]

theorem total_even (even : ∀ a, Even (∑ z, tally d {a} z)) (s : Finset D) :
    Even (total d s) := by
  have he : Even (∑ z, tally d s z) := by
    simp_rw [tally_expand d s]
    rw [sum_comm]
    exact even_sum _ (fun a _ => even a)
  rw [Nat.even_iff] at he ⊢
  unfold total
  rw [← he,Finset.sum_nat_mod,Finset.sum_nat_mod univ 2 (fun z => tally d s z)]
  congr 1
  exact sum_congr rfl fun z _ => (fee_basic (mask d s z) false).2

variable [Fintype D]

theorem single_proper (n : 2 ≤ Fintype.card D) (x : D) : Proper ({x} : Finset D) := by
  rw [← wide_one]
  simp [Wide,card_compl]
  omega

theorem total_rule : CutRule (total d) := by
  refine ⟨fun s => ?_,bill_sub d (fun _ => none)⟩
  apply sum_congr rfl
  intro z _
  have f : tally d sᶜ z + tally d s z = 4 := by
    rw [tally_sum,tally_sum,← sum_add_distrib]
    apply Eq.trans (b := ∑ _ : Four, (1:ℕ))
    · exact sum_congr rfl fun i _ => by by_cases h : d z i ∈ s <;> simp [h]
    · simp [Four]
  rw [tax_tally,tax_tally]
  omega

theorem single_bound (h : SymmetricPorts d) (x : D) :
    Fintype.card D * total d {x} ≤ Fintype.card Z * 4 := by
  have eq : ∑ a : D, total d {a} = Fintype.card D * total d {x} := by
    simp_rw [fun a => constant_single d h a x]
    simp
  rw [← eq]
  unfold total
  rw [sum_comm,← card_univ,← smul_eq_mul,← sum_const]
  refine sum_le_sum fun z _ => ?_
  have he : ∑ a : D, tally d {a} z = 4 := by
    rw [← tally_expand,tally_sum]
    simp [Four]
  exact (sum_le_sum (s := univ) (fun a _ => min_le_left (tally d {a} z) _)).trans he.le



omit [Fintype Z] in
theorem crossing (h : SymmetricPorts d) {s : Finset D} (ok : Proper s) :
    ∃ z i j, d z i ∈ s ∧ d z j ∉ s := by
  by_contra! h0
  let f : D → Bit := fun a => if a ∈ s then 1 else 0
  have he (z : Z) (i j : Four) : f (d z i) = f (d z j) := by
    have e : d z i ∈ s ↔ d z j ∈ s := ⟨h0 z i j,h0 z j i⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.joins f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem atom_bound (h : SymmetricPorts d) {s : Finset D} (m : Minimal (total d) 1 s) :
    Fintype.card Z * 2 * s.card ≤ Fintype.card D * total d s := by
  let B := pieces (total d) s (fun _ => True)
  have ok := wide_one.mp m.good
  have big : 2*1 ≤ s.card+1 := Nat.succ_le_succ m.good.1
  have mem (g : Equiv.Perm D) (v : Equiv.Perm Z) (hg : Moves d g v) :
      s.image g ∈ B := mem_pieces.mpr ⟨card_image_of_injective _ g.injective,total_move d hg s,trivial⟩
  have cover (a : D) : ∃ t ∈ B, a ∈ t := by
    obtain ⟨x,hx⟩ := ok.1
    obtain ⟨g,v,hm,rfl⟩ := h.blocks x a
    exact ⟨_,mem g v hm,mem_image_of_mem _ hx⟩
  obtain ⟨z,i,j,hi,hj⟩ := crossing d h ok
  have two (y : Z) : 2 ≤ ∑ t ∈ B, tax d t y := by
    obtain ⟨g,v,hm,rfl⟩ := h.points z y
    obtain ⟨p,hp⟩ := hm z
    let t := s.image g
    have ti : d (v z) (p i) ∈ t := by rw [hp]; exact mem_image_of_mem _ hi
    have tj : d (v z) (p j) ∉ t := by rw [hp]; exact mt (in_image g s _).mp hj
    have ht : t ∈ B := mem g v hm
    obtain ⟨u,hu,uj⟩ := cover (d (v z) (p j))
    have nt : t ≠ u := fun e => tj (e.symm ▸ uj)
    have dis : Disjoint t u := m.partition (total_rule d) big (fun _ => True) ht hu nt
    have ui := Finset.disjoint_left.mp dis ti
    have sub : ({t,u} : Finset (Finset D)) ⊆ B := by
      intro p hp
      rcases mem_insert.mp hp with rfl|e
      · exact ht
      · exact (mem_singleton.mp e).symm ▸ hu
    apply le_trans _ (sum_le_sum_of_subset sub)
    rw [sum_pair nt]
    exact Nat.add_le_add (tax_pos d ti tj) (tax_pos d uj ui)
  have lo : Fintype.card Z * 2 ≤ B.card * total d s := by
    have e := sum_le_sum (s := univ) (fun z _ => two z)
    rw [sum_comm,sum_const,card_univ,smul_eq_mul] at e
    refine le_trans e ?_
    have eq : ∑ t ∈ B, total d t = ∑ _t ∈ B, total d s :=
      sum_congr rfl fun t ht => (mem_pieces.mp ht).2.1
    rw [sum_const,smul_eq_mul] at eq
    exact eq.le
  have hc : B.card * s.card = Fintype.card D := piece_count m (total_rule d) big cover
  rw [← hc,mul_right_comm B.card]
  exact Nat.mul_le_mul_right _ lo



theorem enough (large : ∀ a, 8 ≤ ∑ z, tally d {a} z) :
    2 * Fintype.card D ≤ Fintype.card Z := by
  have he (z : Z) : ∑ a : D, tally d {a} z = 4 := by
    rw [← tally_expand,tally_sum]
    simp [Four]
  have e := sum_le_sum (s := univ) (fun a _ => large a)
  rw [sum_comm] at e
  simp only [he,sum_const,card_univ,smul_eq_mul] at e
  omega

theorem single_minimum (h : SymmetricPorts d) (x : D) (n : 2 ≤ Fintype.card D)
    (large : ∀ a, 8 ≤ ∑ z, tally d {a} z) :
    4 ≤ total d {x} ∧ ∀ s, Proper s → total d {x} ≤ total d s := by
  have hx := wide_one.mpr (single_proper n x)
  obtain ⟨s,m⟩ := minimal_exists (total d) hx
  have lb := atom_bound d h m
  have hs := m.good.1
  have dn : 0 < Fintype.card D := by omega
  have compare : total d {x} ≤ total d s := by
    rcases Nat.eq_or_lt_of_le hs with e|e
    · obtain ⟨y,rfl⟩ := card_eq_one.mp e.symm
      exact (constant_single d h x y).le
    · apply le_of_mul_le_mul_left _ dn
      apply le_trans (single_bound d h x)
      apply le_trans _ lb
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,fun t ht => compare.trans (m.cost t (wide_one.mpr ht))⟩
  apply le_trans _ (m.cost _ hx)
  apply le_of_mul_le_mul_left _ dn
  apply le_trans _ lb
  have e := enough d large
  have := Nat.mul_le_mul_left (Fintype.card Z * 2) hs
  omega

theorem split_regular (h : SymmetricPorts d) (x : D) (n : 2 ≤ Fintype.card D)
    (large : ∀ a, 8 ≤ ∑ z, tally d {a} z)
    (even : ∀ a, Even (∑ z, tally d {a} z)) :
    ∃ (k : ℕ) (b : Z → Bool), 4 ≤ k ∧
      (∀ a, bill d (fun z => some (b z)) {a} = k) ∧
      ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s := by
  obtain ⟨ge,low⟩ := single_minimum d h x n large
  obtain ⟨b,hb⟩ := finish_split d (total_even d even {x})
    (fun s hs => ⟨low s hs,total_even d even s⟩)
  refine ⟨_,b,ge,fun a => le_antisymm ?_ (hb _ (single_proper n a)).1,fun s hs => (hb s hs).1⟩
  rw [constant_single d h x a]
  apply sum_le_sum
  intro z _
  have := (fee_basic (mask d {a} z) (b z)).1
  unfold tax
  dsimp only
  omega


end Gillibert.Relief
end
end

section
/- Tight rank inequalities and their common refinement. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}

structure Rank (ρ : Finset E → ℕ) : Prop where
  empty : ρ ∅ = 0
  single : ∀ i, ρ {i} ≤ 1
  submod : ∀ A B, ρ (A ∪ B) + ρ (A ∩ B) ≤ ρ A + ρ B

structure Base (ρ : Finset E → ℕ) (x : E → ℚ) : Prop where
  pos : ∀ i, 0 ≤ x i
  bound : ∀ A, ∑ i ∈ A, x i ≤ ρ A
  full : ∑ i, x i = ρ univ

def active (x : E → ℚ) := univ.filter (fun i => 0 < x i)
def frozen (x : E → ℚ) := univ.filter (fun i => ¬0 < x i)

def exacts (ρ : Finset E → ℕ) (x : E → ℚ) :=
  univ.filter (fun A => ∑ i ∈ A, x i = (ρ A : ℚ))

def pattern (ρ : Finset E → ℕ) (x : E → ℚ) (i : E) :=
  (exacts ρ x).filter (fun A => i ∈ A)

@[simp] theorem mem_active {i : E} : i ∈ active x ↔ 0 < x i := by simp [active]
@[simp] theorem mem_frozen {i : E} : i ∈ frozen x ↔ ¬0 < x i := by simp [frozen]
@[simp] theorem mem_exacts {A : Finset E} :
    A ∈ exacts ρ x ↔ ∑ i ∈ A, x i = ρ A := by simp [exacts]

theorem Base.le_one (h : Base ρ x) (r : Rank ρ) (i : E) : x i ≤ 1 := by
  have := h.bound {i}
  rw [sum_singleton] at this
  exact this.trans (by exact_mod_cast r.single i)

theorem Base.subset (h : Base ρ x) {A B : Finset E}
    (eq : ∀ i ∈ active x, i ∈ A ↔ i ∈ B) :
    ∑ i ∈ A, x i = ∑ i ∈ B, x i := by
  have sub : ∀ C : Finset E, ∑ i ∈ C ∩ active x, x i = ∑ i ∈ C, x i := by
    intro C
    apply sum_subset inter_subset_left
    intro i hi hn
    exact le_antisymm (le_of_not_gt (fun t => hn (mem_inter.mpr ⟨hi,mem_active.mpr t⟩))) (h.pos i)
  have he : A ∩ active x = B ∩ active x := by
    ext i
    by_cases hi : i ∈ active x
    · simp only [mem_inter,hi,and_true,eq i hi]
    · simp only [mem_inter,hi,and_false]
  rw [← sub A,← sub B,he]

theorem uncross (r : Rank ρ) (h : Base ρ x) {A B : Finset E}
    (ha : A ∈ exacts ρ x) (hb : B ∈ exacts ρ x) :
    A ∪ B ∈ exacts ρ x ∧ A ∩ B ∈ exacts ρ x := by
  have sub : (ρ (A ∪ B) : ℚ) + ρ (A ∩ B) ≤ ρ A + ρ B := by exact_mod_cast r.submod A B
  have e := sum_union_inter (f := x) (s₁ := A) (s₂ := B)
  rw [mem_exacts] at ha hb
  rw [mem_exacts,mem_exacts]
  constructor <;> linarith [h.bound (A ∪ B),h.bound (A ∩ B)]

theorem class_mass (r : Rank ρ) (h : Base ρ x) (i : E) (hi : i ∈ active x) :
    1 ≤ ∑ j ∈ active x with pattern ρ x j = pattern ρ x i, x j := by
  let S := (exacts ρ x).filter (fun A => i ∈ A)
  let T := (exacts ρ x).filter (fun A => i ∉ A)
  have S₀ : univ ∈ S := mem_filter.mpr ⟨mem_exacts.mpr h.full,mem_univ i⟩
  have T₀ : ∅ ∈ T := mem_filter.mpr ⟨mem_exacts.mpr (by simp [r.empty]),notMem_empty _⟩
  obtain ⟨A,hA,hmin⟩ := S.exists_min_image card ⟨_,S₀⟩
  obtain ⟨B,hB,hmax⟩ := T.exists_max_image card ⟨_,T₀⟩
  obtain ⟨ha,hia⟩ := mem_filter.mp hA
  obtain ⟨hb,hib⟩ := mem_filter.mp hB
  have small : ∀ C ∈ exacts ρ x, i ∈ C → A ⊆ C := by
    intro C hc hi
    have e := eq_of_subset_of_card_le inter_subset_left (hmin (A ∩ C)
      (mem_filter.mpr ⟨(uncross r h ha hc).2,mem_inter.mpr ⟨hia,hi⟩⟩))
    exact e ▸ (inter_subset_right (s₁ := A) (s₂ := C))
  have large : ∀ C ∈ exacts ρ x, i ∉ C → C ⊆ B := by
    intro C hc hi
    have e := eq_of_subset_of_card_le subset_union_left (hmax (B ∪ C)
      (mem_filter.mpr ⟨(uncross r h hb hc).1,fun t => (mem_union.mp t).elim hib hi⟩))
    exact e.symm ▸ (subset_union_right (s₁ := B) (s₂ := C))
  let D := A ∩ B
  have hd : D ∈ exacts ρ x := (uncross r h ha hb).2
  have eq : ∀ j ∈ active x,
      j ∈ (active x).filter (fun t => pattern ρ x t = pattern ρ x i) ↔ j ∈ A \ D := by
    intro j hj
    rw [mem_filter,and_iff_right hj,mem_sdiff]
    constructor
    · intro he
      have ha' : A ∈ pattern ρ x j := he.symm ▸ mem_filter.mpr ⟨ha,hia⟩
      have hb' : B ∉ pattern ρ x j := by
        rw [he]
        exact fun t => hib (mem_filter.mp t).2
      exact ⟨(mem_filter.mp ha').2,fun t => hb' (mem_filter.mpr ⟨hb,(mem_inter.mp t).2⟩)⟩
    · rintro ⟨hjA,hjD⟩
      ext C
      simp only [pattern,mem_filter]
      constructor
      · rintro ⟨hc,hjc⟩
        exact ⟨hc,by_contra fun hn => hjD (mem_inter.mpr ⟨hjA,large C hc hn hjc⟩)⟩
      · exact fun ⟨hc,hic⟩ => ⟨hc,small C hc hic hjA⟩
  have pos : 0 < ∑ j ∈ A \ D, x j :=
    sum_pos' (fun j _ => h.pos j)
      ⟨i,mem_sdiff.mpr ⟨hia,fun t => hib (mem_inter.mp t).2⟩,mem_active.mp hi⟩
  have ht := sum_sdiff (f := x) (show D ⊆ A from inter_subset_left)
  rw [mem_exacts.mp hd,mem_exacts.mp ha] at ht
  have lt : ρ D < ρ A := by
    have t : (ρ D : ℚ) < ρ A := by linarith
    exact_mod_cast t
  have t : (ρ D : ℚ) + 1 ≤ ρ A := by exact_mod_cast lt
  rw [h.subset eq]
  linarith

theorem classes_le_mass (r : Rank ρ) (h : Base ρ x) :
    (((active x).image (pattern ρ x)).card : ℚ) ≤ ∑ i ∈ active x, x i := by
  have maps : ∀ i ∈ active x, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to maps x]
  simpa only [sum_const,nsmul_eq_mul,mul_one] using
    sum_le_sum (s := (active x).image (pattern ρ x)) (f := fun _ => (1 : ℚ))
      (g := fun j => ∑ i ∈ active x with pattern ρ x i = j, x i)
      (by rintro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact class_mass r h i hi)

end
end Gillibert.Clique.Round
end

section
/- A dimension count for iterative rounding with degree constraints.
The upper bounds are strictly less than four, so the token count is strict. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset Module
noncomputable section

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem count_free (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ((active x).image (pattern ρ x)).card + U.card + (frozen x).card < Fintype.card E := by
  have pos : (0 : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    obtain ⟨i,hi,lt⟩ := frac
    exact sum_pos' (fun j _ => sub_nonneg.mpr (h.le_one r j)) ⟨i,hi,sub_pos.mpr lt⟩
  have div : (U.card : ℚ) < ∑ i ∈ active x, (1 - x i) := by
    rcases U.eq_empty_or_nonempty with hu|hu
    · simpa [hu] using pos
    have low : ∀ v ∈ U, (2 : ℚ) < ∑ i ∈ active x ∩ D v, (1 - x i) := by
      intro v hv
      have l : (6 : ℚ) ≤ (active x ∩ D v).card := by exact_mod_cast large v hv
      have f := h.subset (A := active x ∩ D v) (B := D v) (by
        intro i hi
        rw [mem_inter,and_iff_right hi])
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,f]
      linarith [cap v hv]
    have lower := sum_lt_sum_of_nonempty hu low
    have high : ∑ v ∈ U, ∑ i ∈ active x ∩ D v, (1 - x i) ≤
        2 * ∑ i ∈ active x, (1 - x i) := by
      simp only [← filter_mem_eq_inter,sum_filter]
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i hi
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast few i)
        (sub_nonneg.mpr (h.le_one r i))
    rw [sum_const,nsmul_eq_mul] at lower
    linarith
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at div
  have t := classes_le_mass r h
  have l : (((active x).image (pattern ρ x)).card : ℚ) + U.card < (active x).card := by
    linarith
  have l' : ((active x).image (pattern ρ x)).card + U.card < (active x).card := by
    exact_mod_cast l
  have add : (active x).card + (frozen x).card = Fintype.card E := by
    rw [← card_univ]
    exact card_filter_add_card_filter_not (s := univ) (fun i => 0 < x i)
  omega

theorem vanish_on_exacts {d : E → ℚ}
    (hz : ∀ i ∈ frozen x, d i = 0)
    (hf : ∀ p ∈ (active x).image (pattern ρ x),
      ∑ i ∈ active x with pattern ρ x i = p, d i = 0) :
    ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  intro A hA
  have sub : ∑ i ∈ active x ∩ A, d i = ∑ i ∈ A, d i := by
    apply sum_subset inter_subset_right
    intro i hi hn
    exact hz i (mem_frozen.mpr (fun hp => hn (mem_inter.mpr ⟨mem_active.mpr hp,hi⟩)))
  rw [← sub]
  have maps : ∀ i ∈ active x ∩ A, pattern ρ x i ∈ (active x).image (pattern ρ x) :=
    fun i hi => mem_image_of_mem _ (mem_inter.mp hi).1
  rw [← sum_fiberwise_of_maps_to maps d]
  apply sum_eq_zero
  intro p hp
  by_cases hm : A ∈ p
  · have eq : (active x ∩ A).filter (fun i => pattern ρ x i = p) =
        (active x).filter (fun i => pattern ρ x i = p) := by
      ext i
      by_cases hi : pattern ρ x i = p
      · have hai : i ∈ A := (mem_filter.mp (show A ∈ pattern ρ x i by rw [hi]; exact hm)).2
        simp only [mem_filter,mem_inter,hai,and_true]
      · simp only [mem_filter,hi,and_false]
    rw [eq]
    exact hf p hp
  · apply sum_eq_zero
    intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have ha : A ∈ pattern ρ x i := mem_filter.mpr ⟨hA,(mem_inter.mp hi).2⟩
    exact (hm (he ▸ ha)).elim

theorem direction (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ d : E → ℚ, (∃ i, d i < 0) ∧ (∀ i ∈ frozen x, d i = 0) ∧
      (∀ v ∈ U, ∑ i ∈ D v, d i = 0) ∧ ∀ A ∈ exacts ρ x, ∑ i ∈ A, d i = 0 := by
  let K := (active x).image (pattern ρ x)
  let F : (E → ℚ) →ₗ[ℚ] ((↥K → ℚ) × (↥U → ℚ) × (↥(frozen x) → ℚ)) :=
    { toFun := fun d =>
        (fun p => ∑ i ∈ active x with pattern ρ x i = p.val, d i,
         fun v => ∑ i ∈ D v.val, d i, fun i => d i.val)
      map_add' := by intro a b; ext <;> simp [sum_add_distrib]
      map_smul' := by intro c a; ext <;> simp [mul_sum] }
  have ne : ¬Function.Injective F := by
    intro inj
    have le := LinearMap.finrank_le_finrank_of_injective inj
    simp only [finrank_prod,finrank_pi,Fintype.card_coe,K,← Nat.add_assoc] at le
    exact (not_le_of_gt (count_free r h frac few cap large)) le
  have diff : ∃ a b : E → ℚ, F a = F b ∧ ∃ i, a i < b i := by
    unfold Function.Injective at ne
    push Not at ne
    obtain ⟨a,b,he,hne⟩ := ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    rcases lt_or_gt_of_ne hi with hlt|hlt
    · exact ⟨a,b,he,i,hlt⟩
    · exact ⟨b,a,he.symm,i,hlt⟩
  obtain ⟨a,b,he,i,lt⟩ := diff
  have zero : F (a-b) = 0 := by rw [map_sub,he,sub_self]
  have hz : ∀ j ∈ frozen x, (a-b) j = 0 :=
    fun j hj => congrFun (congrArg (fun z => z.2.2) zero) ⟨j,hj⟩
  exact ⟨a-b,⟨i,sub_neg.mpr lt⟩,hz,
    fun v hv => congrFun (congrArg (fun z => z.2.1) zero) ⟨v,hv⟩,
    vanish_on_exacts hz (fun p hp => congrFun (congrArg Prod.fst zero) ⟨p,hp⟩)⟩

end
end Gillibert.Clique.Round
end

section
/- Degree-bounded rounding in the case of two incidences and a strict bound.
This uses the iterative relaxation argument of Király, Lau and Singh. -/
namespace Gillibert.Clique.Round
open scoped Classical
open Finset
noncomputable section

theorem reach {I : Type} [Fintype I] (s d : I → ℚ) (pos : ∀ i, 0 ≤ s i)
    (fix : ∀ i, s i = 0 → d i = 0) (neg : ∃ i, d i < 0) :
    ∃ t : ℚ, (∀ i, 0 ≤ s i + t * d i) ∧ ∃ i, s i ≠ 0 ∧ s i + t * d i = 0 := by
  let A := univ.filter (fun i => d i < 0)
  obtain ⟨i,hi⟩ := neg
  obtain ⟨j,hj,hmin⟩ := A.exists_min_image (fun k => s k / -d k)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have dj := (mem_filter.mp hj).2
  have z : 0 < -d j := neg_pos.mpr dj
  refine ⟨s j / -d j,?_,j,fun e => (ne_of_lt dj) (fix j e),?_⟩
  · intro k
    by_cases hk : d k < 0
    · have h := (le_div_iff₀ (neg_pos.mpr hk)).mp (hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩))
      linarith
    · exact add_nonneg (pos k) (mul_nonneg (div_nonneg (pos j) z.le) (le_of_not_gt hk))
  · have e := div_mul_cancel₀ (s j) z.ne'
    linarith

variable {E V : Type} [Fintype E] {ρ : Finset E → ℕ} {x : E → ℚ}
  {D : V → Finset E} {U : Finset V}

theorem improve (r : Rank ρ) (h : Base ρ x)
    (frac : ∃ i ∈ active x, x i < 1)
    (few : ∀ i, (U.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v ∈ U, ∑ i ∈ D v, x i < 4)
    (large : ∀ v ∈ U, 5 < (active x ∩ D v).card) :
    ∃ y : E → ℚ, Base ρ y ∧ (∀ v ∈ U, ∑ i ∈ D v, y i < 4) ∧ active y ⊆ active x ∧
      (frozen x).card + (exacts ρ x).card < (frozen y).card + (exacts ρ y).card := by
  obtain ⟨d,⟨j,hj⟩,hz,hc,he⟩ := direction r h frac few cap large
  let s : E ⊕ Finset E → ℚ := Sum.elim x (fun A => ρ A - ∑ i ∈ A, x i)
  let a : E ⊕ Finset E → ℚ := Sum.elim d (fun A => - ∑ i ∈ A, d i)
  have ps : ∀ i, 0 ≤ s i := by
    rintro (i|A)
    · exact h.pos i
    · exact sub_nonneg.mpr (h.bound A)
  have fix : ∀ i, s i = 0 → a i = 0 := by
    rintro (i|A) hi
    · exact hz i (mem_frozen.mpr (not_lt.mpr (le_of_eq hi)))
    · have ha := he A (mem_exacts.mpr (sub_eq_zero.mp hi).symm)
      exact neg_eq_zero.mpr ha
  obtain ⟨t,hp,i,hi,ht⟩ := reach s a ps fix ⟨.inl j,hj⟩
  let y := fun j => x j + t * d j
  have eq : ∀ A : Finset E, ∑ j ∈ A, y j =
      (∑ j ∈ A, x j) + t * ∑ j ∈ A, d j := by
    intro A
    simp [y,sum_add_distrib,mul_sum]
  have sub : frozen x ⊆ frozen y := by
    intro j hj
    have := hz j hj
    simpa [y,this] using (mem_frozen.mp hj)
  have sub' : exacts ρ x ⊆ exacts ρ y := by
    intro A hA
    rw [mem_exacts,eq,he A hA,mul_zero,add_zero]
    exact mem_exacts.mp hA
  have base : Base ρ y := by
    refine ⟨fun j => hp (.inl j),?_,mem_exacts.mp (sub' (mem_exacts.mpr h.full))⟩
    intro A
    have hA := hp (.inr A)
    change 0 ≤ (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) at hA
    rw [eq]
    linarith
  refine ⟨y,base,?_,?_,?_⟩
  · intro v hv
    rw [eq,hc v hv,mul_zero,add_zero]
    exact cap v hv
  · intro j hj
    by_contra hn
    exact (mem_frozen.mp (sub (mem_frozen.mpr (fun k => hn (mem_active.mpr k))))) (mem_active.mp hj)
  · rcases i with i|A
    · have ne : i ∉ frozen x := by
        intro h'
        change x i ≠ 0 at hi
        exact hi (le_antisymm (le_of_not_gt (mem_frozen.mp h')) (h.pos i))
      have lt := card_lt_card (show frozen x ⊂ frozen y from
        ⟨sub,fun hn => ne (hn (mem_frozen.mpr (not_lt.mpr (le_of_eq ht))))⟩)
      exact Nat.add_lt_add_of_lt_of_le lt (card_le_card sub')
    · have ne : A ∉ exacts ρ x := fun h' => hi (sub_eq_zero.mpr (mem_exacts.mp h').symm)
      have done : A ∈ exacts ρ y := by
        change (ρ A : ℚ) - (∑ i ∈ A, x i) + t * (-∑ i ∈ A, d i) = 0 at ht
        rw [mem_exacts,eq]
        linarith
      have lt := card_lt_card (show exacts ρ x ⊂ exacts ρ y from ⟨sub',fun hn => ne (hn done)⟩)
      exact Nat.add_lt_add_of_le_of_lt (card_le_card sub) lt

/-- Two occurrences per column, strict fractional degrees below four.
The selected columns span and have degree at most five. -/
theorem round [Fintype V] (r : Rank ρ) (h : Base ρ x)
    (few : ∀ i, (univ.filter (fun v => i ∈ D v)).card ≤ 2)
    (cap : ∀ v, ∑ i ∈ D v, x i < 4) :
    ∃ S : Finset E, ρ univ ≤ ρ S ∧ ∀ v, (S ∩ D v).card ≤ 5 := by
  let ok (y : E → ℚ) := Base ρ y ∧ ∀ v, 5 < (active y ∩ D v).card → ∑ i ∈ D v, y i < 4
  let P := {p : Finset E × Finset (Finset E) // ∃ y, ok y ∧ frozen y = p.1 ∧ exacts ρ y = p.2}
  have : Nonempty P := ⟨⟨(frozen x, exacts ρ x),x,⟨h,fun v _ => cap v⟩,rfl,rfl⟩⟩
  obtain ⟨p,hmax⟩ := Finite.exists_max (fun p : P => p.val.1.card + p.val.2.card)
  obtain ⟨y,⟨base,hw⟩,hy,hz⟩ := p.property
  refine ⟨active y,?_,?_⟩
  · have e : ∑ i ∈ active y, y i = ∑ i, y i :=
      base.subset (fun i hi => iff_of_true hi (mem_univ _))
    have l := base.bound (active y)
    rw [e,base.full] at l
    exact_mod_cast l
  · by_contra hn
    push Not at hn
    obtain ⟨v,hv⟩ := hn
    let U := univ.filter (fun w => 5 < (active y ∩ D w).card)
    have bound : ∀ w ∈ U, ∑ i ∈ D w, y i < 4 := fun w h' => hw w (mem_filter.mp h').2
    have few' : ∀ i, (U.filter (fun w => i ∈ D w)).card ≤ 2 :=
      fun i => (card_le_card (filter_subset_filter _ (subset_univ _))).trans (few i)
    have frac : ∃ i ∈ active y, y i < 1 := by
      by_contra ht
      push Not at ht
      have l : ((active y ∩ D v).card : ℚ) ≤ ∑ i ∈ D v, y i := by
        have eq := base.subset (A := active y ∩ D v) (B := D v) (by
          intro i hi
          rw [mem_inter,and_iff_right hi])
        rw [← eq]
        simpa using sum_le_sum (s := active y ∩ D v) (f := fun _ => (1 : ℚ))
          (g := y) (fun i hi => ht i (mem_inter.mp hi).1)
      have t : (5 : ℚ) < (active y ∩ D v).card := by exact_mod_cast hv
      linarith [hw v hv]
    obtain ⟨z,hz',cap',sub,lt⟩ := improve r base frac few' bound (fun _ hw => (mem_filter.mp hw).2)
    have ho : ok z := by
      refine ⟨hz',fun w lt => cap' w (mem_filter.mpr ⟨mem_univ _,?_⟩)⟩
      exact lt_of_lt_of_le lt (card_le_card (inter_subset_inter sub (Subset.refl _)))
    rw [hy,hz] at lt
    exact (not_le_of_gt lt) (hmax ⟨(frozen z,exacts ρ z),z,ho,rfl,rfl⟩)


end
end Gillibert.Clique.Round
end

section
/- Rank of a family of permitted linear constraints. -/
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {E I V : Type} [Fintype E] [AddCommGroup V] [Module Bit V] [Finite V]
  (κ : E → I → Space V) (P : E → Set I)

def score (S : Finset E) (U : Space V) :=
  finrank Bit V - finrank Bit U + (S ∩ seen κ P U).card

def capacity (S : Finset E) :=
  score κ P S (Finite.exists_min (score κ P S)).choose

theorem capacity_le (S : Finset E) (U : Space V) :
    capacity κ P S ≤ score κ P S U :=
  (Finite.exists_min (score κ P S)).choose_spec U

theorem capacity_realized (S : Finset E) :
    ∃ U, capacity κ P S = score κ P S U :=
  ⟨_,rfl⟩

theorem capacity_rank : Round.Rank (capacity κ P) := by
  have sm (S : Finset E) : capacity κ P S ≤ S.card := by
    refine (capacity_le κ P S ⊤).trans ?_
    simpa [score] using card_le_card (inter_subset_left (s₁ := S)
      (s₂ := seen κ P ⊤))
  refine ⟨Nat.eq_zero_of_le_zero (sm ∅),fun i => (sm {i}).trans (by simp),?_⟩
  intro A B
  obtain ⟨U,hu⟩ := capacity_realized κ P A
  obtain ⟨W,hw⟩ := capacity_realized κ P B
  rw [hu,hw]
  refine (Nat.add_le_add (capacity_le κ P _ (U ⊓ W))
    (capacity_le κ P _ (U ⊔ W))).trans ?_
  have hi : (A ∪ B) ∩ seen κ P (U ⊓ W) ⊆
      (A ∩ seen κ P U) ∪ (B ∩ seen κ P W) := by
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    rcases mem_union.mp h with h|h
    · exact mem_union_left _ (mem_inter.mpr ⟨h,seen_mono κ P inf_le_left h'⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨h,seen_mono κ P inf_le_right h'⟩)
  have both : (A ∪ B) ∩ seen κ P (U ⊓ W) ∩ (A ∩ B ∩ seen κ P (U ⊔ W)) ⊆
      (A ∩ seen κ P U) ∩ (B ∩ seen κ P W) := by
    intro e he
    have hu := (mem_inter.mp (mem_inter.mp he).1).2
    have hv := mem_inter.mp (mem_inter.mp (mem_inter.mp he).2).1
    exact mem_inter.mpr ⟨mem_inter.mpr ⟨hv.1,seen_mono κ P inf_le_left hu⟩,
      mem_inter.mpr ⟨hv.2,seen_mono κ P inf_le_right hu⟩⟩
  have hsup : A ∩ B ∩ seen κ P (U ⊔ W) ⊆ (A ∩ seen κ P U) ∪ (B ∩ seen κ P W) := by
    rw [seen_sup]
    intro e he
    obtain ⟨h,h'⟩ := mem_inter.mp he
    exact mem_union.mpr ((mem_union.mp h').imp (fun hu => mem_inter.mpr ⟨(mem_inter.mp h).1,hu⟩)
      (fun hw => mem_inter.mpr ⟨(mem_inter.mp h).2,hw⟩))
  have hle := Nat.add_le_add (card_le_card (union_subset hi hsup)) (card_le_card both)
  rw [card_union_add_card_inter, card_union_add_card_inter] at hle
  have h := Submodule.finrank_sup_add_finrank_inf_eq U W
  have := (U ⊔ W : Space V).finrank_le
  have := (U ⊓ W : Space V).finrank_le
  unfold score
  omega


theorem full_capacity (m : ℕ) (h : Bound κ P m) :
    finrank Bit V ≤ capacity κ P univ + m := by
  obtain ⟨U,hu⟩ := capacity_realized κ P univ
  rw [hu,score,univ_inter]
  have := h U
  omega

theorem upper_capacity (m : ℕ) (S : Finset E)
    (h : finrank Bit V ≤ capacity κ P S + m) :
    ∀ U : Space V, finrank Bit U ≤ (S ∩ seen κ P U).card + m := by
  intro U
  have hh := capacity_le κ P S U
  rw [score] at hh
  have := U.finrank_le
  omega

theorem on_subset (m : ℕ) (S : Finset E)
    (h : finrank Bit V ≤ capacity κ P S + m) :
    Bound (fun e : ↥S => κ e.val) (fun e => P e.val) m := by
  intro U
  have e : S ∩ seen κ P U =
      (seen (fun e : ↥S => κ e.val) (fun e => P e.val) U).image Subtype.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      exact mem_image.mpr ⟨⟨x,h1⟩,(mem_seen _ _).mpr ((mem_seen _ _).mp h2),rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨i.property,(mem_seen _ _).mpr ((mem_seen (fun e : ↥S => κ e.val) (fun e => P e.val)).mp hi)⟩
  have hh := upper_capacity κ P m S h U
  rw [e,card_image_of_injective _ Subtype.val_injective] at hh
  exact hh


theorem weighted_base (x : E → ℚ) (pos : ∀ i, 0 ≤ x i) (le : ∀ i, x i ≤ 1) (m : ℕ)
    (equal : ∑ i, x i + m = (finrank Bit V : ℚ))
    (cost : ∀ U : Space V, (finrank Bit U : ℚ) ≤ ∑ i ∈ seen κ P U, x i + m)
    (kernel : ∃ U : Space V, finrank Bit U = m ∧ seen κ P U = ∅) :
    Round.Base (capacity κ P) x := by
  have bound (S : Finset E) : ∑ i ∈ S, x i ≤ (capacity κ P S : ℚ) := by
    obtain ⟨U,hu⟩ := capacity_realized κ P S
    rw [hu,score,Nat.cast_add,Nat.cast_sub U.finrank_le]
    have hl := sum_le_univ_sum_of_nonneg (s := S ∪ seen κ P U) (f := x) (fun _ => pos _)
    have ht : ∑ i ∈ S ∪ seen κ P U, x i + ∑ i ∈ S ∩ seen κ P U, x i =
        ∑ i ∈ S, x i + ∑ i ∈ seen κ P U, x i := sum_union_inter
    have hi : ∑ i ∈ S ∩ seen κ P U, x i ≤ ((S ∩ seen κ P U).card : ℚ) := by
      simpa using sum_le_sum (s := S ∩ seen κ P U) (f := x) (g := fun _ => (1 : ℚ))
        (fun i _ => le i)
    linarith [cost U]
  refine ⟨pos,bound,le_antisymm (bound _) ?_⟩
  obtain ⟨U,dim,none⟩ := kernel
  have hl := capacity_le κ P univ U
  rw [score,none,inter_empty,card_empty,add_zero] at hl
  have hl' : (capacity κ P univ : ℚ) ≤ ((finrank Bit V - finrank Bit U : ℕ) : ℚ) := by
    exact_mod_cast hl
  rw [Nat.cast_sub U.finrank_le,dim] at hl'
  linarith

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

theorem double_total {d : ℕ} (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) : Fintype.card A * d = 2 * Fintype.card E := by
  have h := total_cross l r (id : A → A)
  have he (a : A) : boundary l r (univ.filter fun x => id x = a) = sites l r a := by
    ext i
    simp only [mem_boundary,mem_filter,mem_univ,true_and,id,mem_sites]
    have := distinct i
    grind
  have all : cross l r (id : A → A) = univ := by ext i; simp [distinct i]
  simpa only [he,degree,image_id,sum_const,nsmul_eq_mul,card_univ,all,Nat.cast_id] using h

def quota (n d : ℕ) : ℚ := 4 * (n - (1:ℚ)) / ((n:ℚ) * d)

theorem numbers {n d m : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ d)
    (hm : n * d = 2 * m) :
    0 ≤ quota n d ∧ quota n d ≤ 1 ∧
    (m:ℚ) * quota n d + 2 = (n:ℚ) * 2 ∧
    (d:ℚ) * quota n d < 4 := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hd' : 4 ≤ (d:ℚ) := by exact_mod_cast hd
  have hm' : (n:ℚ) * d = 2 * m := by exact_mod_cast hm
  have hn0 : 0 < (n:ℚ) := by linarith
  have hd0 : 0 < (d:ℚ) := by linarith
  unfold quota
  refine ⟨div_nonneg (by linarith) (by positivity),?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · rw [← mul_div_assoc,← eq_sub_iff_add_eq,div_eq_iff (by positivity)]
    linear_combination (-2 * (n:ℚ) + 2) * hm'
  · rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith

theorem quota_bound {n p d m : ℕ} (hn : 2 ≤ n) (hd : 4 ≤ d)
    (hp : p ≤ n) (hle : d * p ≤ 2 * m) :
    2 * (p:ℚ) ≤ (m:ℚ) * quota n d + 2 := by
  have hn' : 2 ≤ (n:ℚ) := by exact_mod_cast hn
  have hd' : 4 ≤ (d:ℚ) := by exact_mod_cast hd
  have hle' : (d:ℚ) * p ≤ 2 * m := by exact_mod_cast hle
  have hp' : (p:ℚ) ≤ n := by exact_mod_cast hp
  have hn0 : 0 < (n:ℚ) := by linarith
  have hd0 : 0 < (d:ℚ) := by linarith
  unfold quota
  rw [← mul_div_assoc,← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  have pos : 0 ≤ (n:ℚ)-1 := by linarith
  linarith only [mul_le_mul_of_nonneg_left hle' pos, mul_le_mul_of_nonneg_left hp' hd0.le]

theorem price {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (U : Space (Signals A)) :
    (finrank Bit U : ℚ) ≤
      ∑ _ ∈ seen kernels (offer l r (fun _ => False)) U, quota (Fintype.card A) d + 2 := by
  let p := fullShade U
  have bound : (finrank Bit U : ℚ) ≤ 2 * (classes p : ℚ) := by
    exact_mod_cast full_dim U
  apply bound.trans
  rw [sum_const,nsmul_eq_mul]
  by_cases hp : 2 ≤ classes p
  · have sub : cross l r p ⊆ seen kernels (offer l r (fun _ => False)) U := by
      intro i hi
      have h := (mem_cross _ _).mp hi
      have ne : ∃ b, shades U b (l i) ≠ shades U b (r i) := by
        by_contra! h'
        exact h (funext h')
      obtain ⟨b,hb⟩ := ne
      exact visible l r _ b (fun h => h.elim) hb
    exact quota_bound hn hd (classes_le p)
      ((cross_bound l r ht p hp).trans (Nat.mul_le_mul_left _ (card_le_card sub)))
  have nc : (classes p:ℚ) ≤ 1 := by exact_mod_cast (show classes p ≤ 1 by omega)
  have hn' : 2 ≤ (Fintype.card A:ℚ) := by exact_mod_cast hn
  have q : 0 ≤ quota (Fintype.card A) d := div_nonneg (by linarith) (by positivity)
  exact (show 2 * (classes p:ℚ) ≤ 2 by linarith).trans
    (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) q))

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] [Nonempty A] (l r : E → A)

omit [Fintype A] in
theorem silent : ∃ U : Space (Signals A), finrank Bit U = 2 ∧
    seen kernels (offer l r (fun _ => False)) U = ∅ := by
  let k : (Bool → Bit) →ₗ[Bit] Signals A :=
    { toFun := fun f _ => f
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hk : Function.Injective k := fun _ _ he => congrFun he (Classical.arbitrary A)
  refine ⟨k.range,?_,eq_empty_iff_forall_notMem.mpr ?_⟩
  · rw [LinearMap.finrank_range_of_inj hk, Module.finrank_pi, Fintype.card_bool]
  intro i hi
  obtain ⟨x,_,hx⟩ := (mem_seen _ _).mp hi
  apply hx
  rintro f ⟨g,rfl⟩
  exact rfl

theorem rounded {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) :
    ∃ S : Finset E, (∀ a, (S ∩ sites l r a).card ≤ 5) ∧
      ∃ c : ↥S → Bool, ∀ b, LinkedBy c (fun e => l e.val) (fun e => r e.val) b := by
  have hm := double_total l r distinct degree
  let n := Fintype.card A
  let w := quota n d
  let P := offer l r (fun _ => False)
  have dim : finrank Bit (Signals A) = n * 2 := by simp [Signals,n,finrank_pi_fintype]
  obtain ⟨pos,le,hfull,hcap⟩ := numbers hn hd hm
  have total : ∑ _ : E, w + (2:ℕ) = (finrank Bit (Signals A) : ℚ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,dim,Nat.cast_mul]
    simpa only [Nat.cast_ofNat] using hfull
  have hbase := weighted_base kernels P (fun _ => w) (fun _ => pos) (fun _ => le)
    2 total (price l r hn hd ht) (silent l r)
  have few (i : E) : (univ.filter fun a => i ∈ sites l r a).card ≤ 2 := by
    have sub : (univ.filter fun a => i ∈ sites l r a) ⊆ {l i,r i} := by
      intro a ha
      simpa only [mem_insert,mem_singleton,eq_comm] using (mem_sites _ _).mp (mem_filter.mp ha).2
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
  have cap (a : A) : ∑ _ ∈ sites l r a, w < (4:ℚ) := by
    rw [sum_const,nsmul_eq_mul,degree]
    exact hcap
  obtain ⟨S,hS,lim⟩ := Round.round (capacity_rank kernels P) hbase few cap
  have full : capacity kernels P univ + 2 = finrank Bit (Signals A) := by
    rw [hbase.full] at total
    exact_mod_cast total
  have hb := on_subset kernels P 2 S (by omega)
  obtain ⟨c,_,hc⟩ := split_colors (fun e : ↥S => l e.val) (fun e => r e.val)
    (fun _ => False) hb
  exact ⟨S,lim,c,hc⟩


def BoundDegree (l r : E → A) (S : Finset E) (k : ℕ) :=
  ∀ a, (S ∩ sites l r a).card ≤ k

def ConnectedOn (l r : E → A) (S : Finset E) :=
  ∀ f : A → Bit, (∀ e ∈ S, f (l e) = f (r e)) → ∀ x y, f x = f y

def EvenOn (l r : E → A) (S : Finset E) :=
  ∀ f : A → Bit, ∑ e ∈ S, (f (l e) + f (r e)) = 0

omit [Fintype A] [Nonempty A] in
theorem even_degree {S : Finset E} (distinct : ∀ i, l i ≠ r i)
    (ev : EvenOn l r S) (a : A) : Even (S ∩ sites l r a).card := by
  let f := fun x => if x = a then (1:Bit) else 0
  have t := ev f
  have each (e : E) : f (l e) + f (r e) =
      if e ∈ sites l r a then 1 else 0 := by
    have := distinct e
    unfold f
    simp only [mem_sites]
    split_ifs <;> first | solve | simp | grind
  simp_rw [each] at t
  rw [sum_boole,filter_mem_eq_inter] at t
  exact even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp t)

theorem eulerian_subset {d : ℕ} (hn : 2 ≤ Fintype.card A) (hd : 4 ≤ d)
    (ht : Tough l r d) (distinct : ∀ i, l i ≠ r i)
    (degree : ∀ a, (sites l r a).card = d) :
    ∃ S : Finset E, ConnectedOn l r S ∧ EvenOn l r S ∧ BoundDegree l r S 4 := by
  obtain ⟨T,small,c,hc⟩ := rounded l r hn hd ht distinct degree
  obtain ⟨w,link,bal,hs⟩ := corrected c _ _ (hc false) (hc true)
  let F : E → Prop := fun e => ∃ h : e ∈ T, w ⟨e,h⟩ = r e
  let S := T.filter F
  have fe (e : ↥T) : F e.val ↔ w e = r e.val := by
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · exact fun h => ⟨e.property,h⟩
  have ev : EvenOn l r S := by
    intro f
    rw [show S = T.filter F from rfl,sum_filter,sum_subtype T (fun i => Iff.rfl)]
    refine Eq.trans ?_ (bal f)
    apply sum_congr rfl
    intro i _
    by_cases h : F i.val
    · rw [if_pos h,(fe i).mp h]
    · have h' := (hs i).resolve_right (mt (fe i).mpr h)
      rw [if_neg h,h',bit_add]
  refine ⟨S,?_,ev,?_⟩
  · intro f hf
    apply link f
    intro e
    rcases hs e with h|h
    · rw [h]
    · rw [h]
      exact hf _ (mem_filter.mpr ⟨e.property,(fe e).mpr h⟩)
  · intro a
    obtain ⟨k,hk⟩ := even_degree l r distinct ev a
    have le := (card_le_card (inter_subset_inter (filter_subset F T) (Subset.refl _))).trans (small a)
    change (S ∩ sites l r a).card ≤ 5 at le
    omega



end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

def Room (F : Finset E) :=
  ∀ (B C : Type) (p : A → B) (q : A → C),
    classes p + classes q ≤ ((cross l r p \ F) ∪ cross l r q).card + 2

theorem split_of_room [Nonempty A] {F : Finset E} (h : Room l r F) :
    ∃ c : E → Bool, (∀ e ∈ F, c e = true) ∧ ∀ i, LinkedBy c l r i := by
  apply split_colors l r (fun e => e ∈ F)
  intro U
  have b := h _ _ (shades U false) (shades U true)
  have d := dim_estimate U (shades U false) (shades U true)
    (fun _ _ h => h) (fun _ _ h => h)
  refine (d.trans b).trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro e he
  rcases mem_union.mp he with he | he
  · obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    exact visible l r _ false (fun hi => (h₂ hi).elim) ((mem_cross _ _).mp h₁)
  · exact visible l r _ true (fun _ => rfl) ((mem_cross _ _).mp he)

theorem room_of_packing {F : Finset E}
    (h : ∀ (B : Type) (p : A → B), 2 * classes p ≤ (cross l r p \ F).card + 2) :
    Room l r F := by
  intro B C p q
  have h₁ := (h B p).trans (Nat.add_le_add_right (card_le_card
    (subset_union_left (s₂ := cross l r q))) _)
  have h₂ := (h C q).trans (Nat.add_le_add_right (card_le_card
    (sdiff_subset.trans (subset_union_right (s₁ := cross l r p \ F)))) _)
  omega

theorem room_of_four {F : Finset E} (t : Tough l r 4) (hf : F.card ≤ 4)
    (keep : ∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F) :
    Room l r F := by
  intro B C p q
  let L := (cross l r p \ F) ∪ cross l r q
  have hq : 2 ≤ classes q → 2 * classes q ≤ L.card := by
    intro hq
    have := cross_bound l r t q hq
    exact (show 2 * classes q ≤ (cross l r q).card by omega).trans
      (card_le_card subset_union_right)
  have hp : 2 ≤ classes p → 2 * classes p ≤ L.card + 4 := by
    intro hp
    have := cross_bound l r t p hp
    have sz : (cross l r p \ F).card ≤ L.card := card_le_card subset_union_left
    have he := card_le_card (show cross l r p ⊆ (cross l r p \ F) ∪ F by
      intro i hi
      by_cases h : i ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
    have := he.trans (card_union_le _ _)
    omega
  have small : 2 ≤ classes p → 0 < L.card := by
    intro hp
    have pos : 0 < (univ.image p).card := (by change 0 < classes p; omega)
    obtain ⟨b,hb⟩ := card_pos.mp pos
    obtain ⟨i,hi,hf⟩ := not_subset.mp (keep _ (fiber_proper hp hb))
    refine card_pos.mpr ⟨i,mem_union_left _ (mem_sdiff.mpr ⟨?_,hf⟩)⟩
    rw [mem_cross]
    intro eq
    exact (mem_boundary _ _).mp hi (by simp [eq])
  change classes p + classes q ≤ L.card + 2
  omega

end Gillibert.Relief
end
end

section
/- An Euler trail argument on edge *labels*.  Repeated endpoints, loops
and parallel edges are all allowed and use no multigraph library. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} {l r : E → A}

def Step (l r : E → A) (e : E) (x y : A) : Prop :=
  (l e = x ∧ r e = y) ∨ (r e = x ∧ l e = y)

def Touch (l r : E → A) (e : E) (x : A) : Prop := l e = x ∨ r e = x

inductive Trace (l r : E → A) : A → A → List E → Prop
  | nil (x : A) : Trace l r x x []
  | cons {x y z : A} {e : E} {s : List E} :
      Step l r e x y → Trace l r y z s → Trace l r x z (e :: s)

variable {x y z : A} {e : E} {s t : List E}

theorem Step.left (h : Step l r e x y) : Touch l r e x :=
  h.elim (fun a => .inl a.1) (fun b => .inr b.1)

theorem Step.right (h : Step l r e x y) : Touch l r e y :=
  h.elim (fun a => .inr a.2) (fun b => .inl b.2)

theorem Trace.append (h : Trace l r x y s) (h' : Trace l r y z t) :
    Trace l r x z (s ++ t) := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he (ih h')

theorem Trace.split (p : A) (h : Trace l r x y s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ a b : List E, s = a ++ b ∧ Trace l r x p a ∧ Trace l r p y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    rcases List.mem_cons.mp he with rfl|hs
    · have hxy : p = x ∨ p = y := by unfold Step at hu; unfold Touch at hp; grind
      rcases hxy with rfl|rfl
      · exact ⟨[],_,rfl,.nil _,.cons hu h⟩
      · exact ⟨[e],_,rfl,.cons hu (.nil _),h⟩
    · obtain ⟨a,b,hab,ha,hb⟩ := ih hs
      exact ⟨u :: a,b,by rw [hab]; rfl,.cons hu ha,hb⟩

theorem Trace.rotate (p : A) (h : Trace l r x x s) (he : e ∈ s) (hp : Touch l r e p) :
    ∃ t, Trace l r p p t ∧ s.Perm t := by
  obtain ⟨a,b,rfl,ha,hb⟩ := h.split p he hp
  exact ⟨b ++ a,hb.append ha,List.perm_append_comm⟩

theorem Trace.boundary [DecidableEq E] (h : Trace l r x y s) (hn : s.Nodup) (f : A → Bit) :
    ∑ e ∈ s.toFinset, (f (l e) + f (r e)) = f x + f y := by
  induction h with
  | nil => simp [bit_add]
  | @cons x y z e s he _ ih =>
    obtain ⟨he',hs⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using he'),ih hs]
    have hxy : f (l e) + f (r e) = f x + f y := by
      rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · exact add_comm _ _
    rw [hxy,add_assoc,← add_assoc (f y),bit_add,zero_add]

theorem Trace.chain {R : E → E → Prop}
    (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → R i j)
    (h : Trace l r x y s) (hn : s.Nodup) : s.IsChain R := by
  induction h with
  | nil => simp
  | @cons x y z e s he hs ih =>
    obtain ⟨he',hn'⟩ := List.nodup_cons.mp hn
    cases s with
    | nil => simp
    | cons i t =>
      have hi : Touch l r i y := by cases hs with | cons a _ => exact a.left
      exact List.isChain_cons_cons.mpr ⟨adj y e i he.right hi
        (fun h => he' (List.mem_cons.mpr (.inl h))),ih hn'⟩

variable [Fintype E] [Nonempty E]

/-- Every connected even collection of indexed edges can be exhausted by one trail. -/
theorem euler (h : Linked l r) (b : Balanced l r) :
    ∃ x s, Trace l r x x s ∧ s.Nodup ∧ ∀ e, e ∈ s := by
  let T := {s : Finset E // ∃ x y t, Trace l r x y t ∧ t.Nodup ∧ t.toFinset = s}
  let e₀ := Classical.arbitrary E
  have : Nonempty T := ⟨⟨∅,l e₀,l e₀,[],.nil _,by simp,by simp⟩⟩
  obtain ⟨u,hu⟩ := Finite.exists_max (fun t : T => t.val.card)
  obtain ⟨x,y,s,hs,hn,hse⟩ := u.property
  have maximal : ∀ {p q t}, Trace l r p q t → t.Nodup → t.toFinset.card ≤ s.toFinset.card :=
    fun {p q t} ht nt => by rw [hse]; exact hu ⟨_,p,q,t,ht,nt,rfl⟩
  have start : ∀ {p q t}, Trace l r p q t → s.Perm t →
      ∀ e, Touch l r e p → e ∈ s := by
    intro p q t ht perm e he
    by_contra hn'
    have hnt : e ∉ t := fun h' => hn' (perm.mem_iff.mpr h')
    obtain ⟨a,ha⟩ : ∃ a, Step l r e a p := by
      rcases he with he|he
      · exact ⟨r e,.inr ⟨rfl,he⟩⟩
      · exact ⟨l e,.inl ⟨rfl,he⟩⟩
    have nd := perm.nodup_iff.mp hn
    have le := maximal (.cons ha ht) (List.nodup_cons.mpr ⟨hnt,nd⟩)
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mpr ⟨hnt,nd⟩),
        List.toFinset_card_of_nodup hn,List.length_cons,perm.length_eq] at le
    omega
  have hx : ∀ e, Touch l r e x → e ∈ s := start hs (.refl s)
  have heq : y = x := by
    by_contra ne
    let f : A → Bit := fun p => if p = x then 1 else 0
    have hf := b f
    have red : ∑ e ∈ s.toFinset, (f (l e) + f (r e)) =
        ∑ e, (f (l e) + f (r e)) := by
      apply Finset.sum_subset (subset_univ _)
      intro e _ hn'
      have hn'' : e ∉ s := fun he => hn' (List.mem_toFinset.mpr he)
      have hl : l e ≠ x := fun a => hn'' (hx e (.inl a))
      have hr : r e ≠ x := fun a => hn'' (hx e (.inr a))
      simp [f,hl,hr]
    have bz := (hs.boundary hn f).symm.trans (red.trans hf)
    simp [f,ne] at bz
  subst y
  let used (a : A) := ∃ i ∈ s, Touch l r i a
  have all_inc : ∀ a, used a → ∀ e, Touch l r e a → e ∈ s := by
    rintro a ⟨i,hi,ha⟩
    obtain ⟨t,ht,pt⟩ := hs.rotate a hi ha
    exact start ht pt
  have used_some : ∃ a, used a := by
    have le := maximal (Trace.cons (.inl ⟨rfl,rfl⟩ : Step l r e₀ (l e₀) (r e₀))
      (.nil _)) (by simp)
    have pos : 0 < s.toFinset.card := by simpa using le
    obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
    exact ⟨_,i,List.mem_toFinset.mp hi,.inl rfl⟩
  let f : A → Bit := fun a => if used a then 1 else 0
  have hconstant : ∀ x y, f x = f y := by
    apply h f
    intro i
    have he : used (l i) ↔ used (r i) := by
      constructor
      · intro hl
        exact ⟨i,all_inc _ hl i (.inl rfl),.inr rfl⟩
      · intro hr
        exact ⟨i,all_inc _ hr i (.inr rfl),.inl rfl⟩
    simp [f,he]
  refine ⟨x,s,hs,hn,?_⟩
  intro i
  obtain ⟨a,ha⟩ := used_some
  have hli : used (l i) := by
    by_contra hn'
    have eq := hconstant a (l i)
    simp [f,ha,hn'] at eq
  exact all_inc _ hli i (.inl rfl)

theorem path_of_incidence [Finite A] [Nonempty A] [DecidableEq E]
    (H : E → A → Prop) (hn : ∀ e, ∃ x, H e x) (hb : Bound kernels (admissible H) 2)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨l,r,hl,hr,he⟩ := representatives H hn hb
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

def Local (F : Finset E) (x y : E → A) : Prop :=
  (∀ i, Touch l r i (x i) ∧ Touch l r i (y i)) ∧
  (∀ i ∈ F, x i = y i) ∧
  (∀ f : A → Bit, ∑ i, (if i ∈ F then f (x i) else f (x i) + f (y i)) = 0) ∧
  (∀ f : A → Bit, (∀ i, f (x i) = f (y i)) → ∀ i j, f (x i) = f (x j))

theorem even_bit {m : ℕ} (hm : Even m) (b : Bit) : m • b = 0 := by
  obtain ⟨k,rfl⟩ := hm
  rw [add_smul,bit_add]

/-- Add the prescribed incidences as temporary edges to one common vertex.
Their number is even. Each of these labels can still choose its attachment. -/
theorem adjust [Nonempty A] {F : Finset E} (hf : Even F.card)
    (c : E → Bool) (hc : LinkedBy c l r true) :
    ∃ a : E → Bit, ∀ f : A → Bit,
      ∑ i, (((if c i then 0 else f (l i) + f (r i)) +
        a i * (if c i then f (l i) + f (r i) else 0)) +
        (if i ∈ F then f (l i) else 0)) = 0 := by
  let z := Classical.arbitrary A
  let u := Sum.elim l (fun i : ↥F => l i.val)
  let v := Sum.elim r (fun _ : ↥F => z)
  let t := Sum.elim c (fun _ : ↥F => false)
  have link : LinkedBy t u v true := by
    intro f h
    exact hc f fun e he => h (.inl e) he
  obtain ⟨a,ha⟩ := parity_correction t u v link
  refine ⟨fun i => a (.inl i),fun f => ?_⟩
  have hh := ha f
  rw [Fintype.sum_sum_type] at hh
  simp only [t,u,v,Sum.elim_inl,Sum.elim_inr,Bool.false_eq_true,if_false,mul_zero,
    add_zero] at hh
  rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_subtype F (fun _ => Iff.rfl)]
  have he : ∑ i : ↥F, (f (l i.val) + f z) = ∑ i : ↥F, f (l i.val) := by
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_coe,even_bit hf,add_zero]
  rwa [he] at hh

theorem local_of_room [Fintype A] [Nonempty A] (F : Finset E)
    (hf : Even F.card) (h : Room l r F) : ∃ x y, Local l r F x y := by
  obtain ⟨c,force,span⟩ := split_of_room l r h
  obtain ⟨a,adj⟩ := adjust l r hf c (span true)
  let x (i : E) := if i ∈ F ∧ a i ≠ 0 then r i else l i
  let y (i : E) := if i ∈ F then x i else if c i ∧ a i = 0 then l i else r i
  refine ⟨x,y,?_,?_,?_,?_⟩
  · intro i
    unfold Touch
    simp only [x,y]
    split_ifs <;> simp
  · intro i hi
    simp [y,hi]
  · intro f
    rw [← adj f]
    apply sum_congr rfl
    intro i _
    by_cases h : i ∈ F
    · by_cases ha : a i = 0
      · simp [x,h,force i h,ha]
      · simp [x,h,force i h,bit_nonzero _ ha,add_comm]
        rw [← add_assoc,bit_add,zero_add]
    · by_cases hc : c i = true
      · by_cases ha : a i = 0
        · simp [x,y,h,hc,ha,bit_add]
        · simp [x,y,h,hc,bit_nonzero _ ha]
      · simp [x,y,h,hc]
  · intro f h
    have hh := span false f (by
      intro i hi
      have hn : i ∉ F := fun hf => by simpa [hi] using force i hf
      simpa [x,y,hi,hn] using h i)
    exact fun i j => hh _ _

end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] [Fintype A] (l r : E → A)

def Super : Prop :=
  Tough l r 4 ∧ ∀ s : Finset A, 2 ≤ s.card → 2 ≤ sᶜ.card → 5 ≤ (boundary l r s).card

omit [Fintype A] in
theorem single_site (ne : ∀ i, l i ≠ r i) (x : A) :
    boundary l r {x} = sites l r x := by
  ext i
  simp only [mem_boundary,mem_singleton,mem_sites]
  have := ne i
  grind

theorem bad_site {F : Finset E} (s : Super l r)
    (ne : ∀ i, l i ≠ r i) (size : F.card ≤ 4)
    (bad : ¬∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F) :
    ∃ z, F = sites l r z := by
  push Not at bad
  obtain ⟨p,hp,sub⟩ := bad
  have large := s.1 p hp
  have small := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (size.trans large)
  rw [← eq]
  have hl := card_pos.mpr hp.1
  have hr := card_pos.mpr hp.2
  by_cases h : 2 ≤ p.card
  · have := s.2 p h
    obtain ⟨z,hz⟩ := card_eq_one.mp (show pᶜ.card = 1 by omega)
    have hc : boundary l r p = boundary l r pᶜ := by
      ext i
      simp only [mem_boundary,mem_compl]
      tauto
    exact ⟨z,hc.trans (hz ▸ single_site l r ne z)⟩
  obtain ⟨z,rfl⟩ := card_eq_one.mp (show p.card = 1 by omega)
  exact ⟨z,single_site l r ne z⟩

theorem extension_classes {B : Type} (z : A) (p : {x : A // x ≠ z} → B)
    (q : A → Option B) (hoz : q z = none)
    (hq : ∀ x : {x : A // x ≠ z}, q x.val = some (p x)) :
    classes p + 1 ≤ classes q := by
  let : DecidableEq (Option B) := fun a b => Classical.propDecidable (a = b)
  let T := (univ.image p).image (some : B → Option B)
  have no : none ∉ T := by simp [T]
  have eq : T.card = classes p := card_image_of_injective _ (Option.some_injective _)
  have sub : insert none T ⊆ univ.image q := by
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact mem_image.mpr ⟨z,mem_univ _,hoz⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x.val,mem_univ _,hq x⟩
  have h := card_le_card sub
  rw [card_insert_of_notMem no,eq] at h
  exact h

theorem trimmed (t : Tough l r 4) (F : Finset E) (small : F.card ≤ 4)
    (z : A) (L R : E → {x : A // x ≠ z})
    (reg : ∀ i ∉ F, (L i).val = l i ∧ (R i).val = r i) :
    Room L R F := by
  apply room_of_packing
  intro B p
  by_cases h : classes p = 0
  · omega
  let q : A → Option B := fun a => if ha : a ≠ z then some (p ⟨a,ha⟩) else none
  have hq (a : {x : A // x ≠ z}) : q a.val = some (p a) := by simp [q,a.property]
  have big := extension_classes z p q (by simp [q]) hq
  have h1 := cross_bound l r t q (by omega)
  have sub : cross l r q ⊆ (cross L R p \ F) ∪ F := by
    intro i hi
    by_cases h : i ∈ F
    · exact mem_union_right _ h
    obtain ⟨a,b⟩ := reg i h
    refine mem_union_left _ (mem_sdiff.mpr ⟨(mem_cross _ _).mpr ?_,h⟩)
    intro eq
    exact (mem_cross _ _).mp hi (by rw [← a,← b,hq,hq,eq])
  have := (card_le_card sub).trans (card_union_le _ _)
  omega


theorem local_of_super [Nonempty A] [Nonempty E]
    (s : Super l r) (ne : ∀ i, l i ≠ r i)
    (F : Finset E) (small : F.card ≤ 4) (hf : Even F.card) :
    ∃ x y, Local l r F x y := by
  by_cases h : ∀ p : Finset A, Proper p → ¬ boundary l r p ⊆ F
  · exact local_of_room l r F hf (room_of_four l r s.1 small h)
  obtain ⟨z,hz⟩ := bad_site l r s ne small h
  let L : E → {a : A // a ≠ z} := fun i =>
    if h : l i = z then ⟨r i,fun eq => ne i (h.trans eq.symm)⟩ else ⟨l i,h⟩
  let R : E → {a : A // a ≠ z} := fun i =>
    if h : r i = z then ⟨l i,fun eq => ne i (eq.trans h.symm)⟩ else ⟨r i,h⟩
  have reg (i : E) (hi : i ∉ F) : (L i).val = l i ∧ (R i).val = r i := by
    rw [hz,mem_sites,not_or] at hi
    simp [L,R,hi.1,hi.2]
  have sub (i : E) (a : {x : A // x ≠ z}) (ha : Touch L R i a) :
      Touch l r i a.val := by
    rcases ha with rfl|rfl
    · unfold Touch L
      split <;> simp
    · unfold Touch R
      split <;> simp
  have : Nonempty {a : A // a ≠ z} := ⟨L (Classical.arbitrary E)⟩
  obtain ⟨x,y,h,fx,bal,conn⟩ :=
    local_of_room L R F hf (trimmed l r s.1 F small z L R reg)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun a => f a.val),
    fun f => conn (fun a => f a.val)⟩



end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D E : Type}

structure Links (h : E → D) (w : E → Z) (F : Finset E) : Prop where
  few : ∀ a, (F.filter fun e => h e = a).card ≤ 4
  par : ∀ a, Even (F.filter fun e => h e = a).card
  bal : ∀ f : Z → Bit, ∑ e ∈ F, f (w e) = 0
  conn : ∀ g : D → Bit,
    (∀ i ∈ F, ∀ j ∈ F, w i = w j → g (h i) = g (h j)) → ∀ a b, g a = g b

def pin (b : Z → Bool) (x : Z × Bool) (j : Bool) : Z × Four :=
  (x.1,socket (b x.1) x.2 j)

theorem pin_inj (b : Z → Bool) {x y : Z × Bool} {i j : Bool}
    (eq : pin b x i = pin b y j) : x = y ∧ i = j := by
  rcases x with ⟨z,u⟩
  rcases y with ⟨t,v⟩
  obtain rfl : z = t := congrArg Prod.fst eq
  cases h : b z <;> simp [pin,socket,h,and_comm] at * <;> tauto

variable (d : Z → Four → D) (b : Z → Bool)

def way (x : Z × Bool) (i : Bool) := d (pin b x i).1 (pin b x i).2

abbrev Joining := {x : Z × Bool // way d b x false ≠ way d b x true}

def endAt (i : Bool) (x : Joining d b) := way d b x.val i

variable [Fintype Z]

theorem split_cut (s : Finset D) :
    (boundary (endAt d b false) (endAt d b true) s).card = bill d (fun z => some (b z)) s := by
  let C := fun x => ¬(way d b x false ∈ s ↔ way d b x true ∈ s)
  let P := fun x => way d b x false ≠ way d b x true
  let f := fun x => if C x then (1:ℕ) else 0
  have he : (boundary (endAt d b false) (endAt d b true) s).card = ∑ x : Joining d b, f x.val := by
    dsimp only [f]
    rw [sum_boole (R := ℕ) (fun x : Joining d b => C x.val),Nat.cast_id]
    congr 1
  have sub : ∑ x : Joining d b, f x.val = ∑ x, f x := by
    have e : ∑ x ∈ univ.filter P, f x = ∑ x : Joining d b, f x.val :=
      sum_subtype _ (fun x => by simp [P]) _
    rw [← e,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : P x
    · rw [if_pos h]
    · have eq : way d b x false = way d b x true := of_not_not h
      rw [if_neg h]
      simp [f,C,eq]
  have cost (z : Z) (i : Bool) :
      f (z,i) = pairCost (mask d s z) (b z) i := by
    simp [f,C,way,pin,pairCost,mask]
    grind
  rw [he,sub,Fintype.sum_prod_type]
  unfold bill
  apply sum_congr rfl
  intro z _
  simp only [Fintype.sum_bool,cost,fee]
  omega

variable [Fintype D] [Nonempty D]

theorem choose_joins {k : ℕ} (ge : 4 ≤ k) (n : 2 ≤ Fintype.card D)
    (deg : ∀ a, bill d (fun z => some (b z)) {a} = k)
    (ok : ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s) :
    ∃ S : Finset (Joining d b), ConnectedOn (endAt d b false) (endAt d b true) S ∧
      ∀ a, (S ∩ sites (endAt d b false) (endAt d b true) a).card ≤ 4 ∧
        Even (S ∩ sites (endAt d b false) (endAt d b true) a).card := by
  have ne (i : Joining d b) : endAt d b false i ≠ endAt d b true i := i.property
  have de (a : D) : (sites (endAt d b false) (endAt d b true) a).card = k := by
    rw [← single_site _ _ ne,split_cut,deg]
  have ht : Tough (endAt d b false) (endAt d b true) k := by
    intro s hs
    rw [split_cut]
    exact ok _ hs
  obtain ⟨S,hc,he,hl⟩ := eulerian_subset _ _ n ge ht ne de
  refine ⟨S,hc,fun a => ?_⟩
  have heq : S ∩ sites (endAt d b false) (endAt d b true) a =
      @Inter.inter (Finset (Joining d b)) (@Finset.instInter _ (fun x y => Classical.propDecidable (x = y)))
        S (sites (endAt d b false) (endAt d b true) a) := by
    congr 2
    exact Subsingleton.elim _ _
  rw [heq]
  exact ⟨hl a,even_degree _ _ ne he a⟩



theorem connected_pins (h : E → D) (w : E → Z) (p : Z × Four → E)
    (inj : Function.Injective p) (hz : ∀ z i, w (p (z,i)) = z) (hd : ∀ z i, h (p (z,i)) = d z i)
    {k : ℕ} (ge : 4 ≤ k) (n : 2 ≤ Fintype.card D)
    (deg : ∀ a, bill d (fun z => some (b z)) {a} = k)
    (ok : ∀ s, Proper s → k ≤ bill d (fun z => some (b z)) s) :
    ∃ F, Links h w F := by
  obtain ⟨S,hc,small⟩ := choose_joins d b ge n deg ok
  let L : Joining d b × Bool → E := fun x => p (pin b x.1.val x.2)
  have li : Function.Injective L := by
    rintro ⟨x,i⟩ ⟨y,j⟩ e
    obtain ⟨a,rfl⟩ := pin_inj b (inj e)
    exact Prod.ext (Subtype.ext a) rfl
  have lp (x : Joining d b) (i : Bool) : w (L (x,i)) = x.val.1 :=
    hz x.val.1 (socket (b x.val.1) x.val.2 i)
  have le (x : Joining d b) (i : Bool) : h (L (x,i)) = endAt d b i x :=
    hd x.val.1 (socket (b x.val.1) x.val.2 i)
  let F := (S ×ˢ univ).image L
  have mem (x : Joining d b) (hx : x ∈ S) (i : Bool) : L (x,i) ∈ F :=
    mem_image_of_mem _ (mem_product.mpr ⟨hx,mem_univ i⟩)
  have cnt (a : D) : (F.filter fun e => h e = a).card =
      (S ∩ sites (endAt d b false) (endAt d b true) a).card := by
    let T := sites (endAt d b false) (endAt d b true) a
    have e (x : Joining d b) :
        (if h (L (x,true)) = a then 1 else (0:ℕ)) + (if h (L (x,false)) = a then 1 else 0)
          = if x ∈ T then 1 else 0 := by
      have ne : endAt d b false x ≠ endAt d b true x := x.property
      simp only [le,T,mem_sites]
      split_ifs <;> grind
    rw [← Nat.cast_id (F.filter fun i => h i = a).card,← sum_boole (R := ℕ) (fun i => h i = a)]
    unfold F
    rw [sum_image li.injOn,sum_product]
    simp only [Fintype.sum_bool,e]
    rw [sum_boole,filter_mem_eq_inter,Nat.cast_id]
  refine ⟨F,fun a => (cnt a).le.trans (small a).1,
    fun a => by rw [cnt]; exact (small a).2,?_,?_⟩
  · intro f
    unfold F
    rw [sum_image li.injOn,sum_product]
    simp only [Fintype.sum_bool,lp,bit_add,sum_const_zero]
  · intro g hg
    apply hc g
    intro x hx
    rw [← le,← le]
    exact hg _ (mem x hx false) _ (mem x hx true) (by rw [lp,lp])


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {Z D E : Type} (h : E → D) (w : E → Z)

structure Motion (g : Equiv.Perm D) (v : Equiv.Perm Z) (u : Equiv.Perm E) : Prop where
  group : ∀ i, h (u i) = g (h i)
  point : ∀ i, w (u i) = v (w i)

structure Action : Prop where
  blocks : ∀ a b, ∃ g v u, Motion h w g v u ∧ g a = b
  points : ∀ x y, ∃ g v u, Motion h w g v u ∧ v x = y
  joins : ∀ f : D → Bit, (∀ i j, w i = w j → f (h i) = f (h j)) → ∀ a b, f a = f b

theorem relabel (p : Z × Four ≃ E) (hp : ∀ z i, w (p (z,i)) = z)
    (act : Action h w) :
    SymmetricPorts (fun z i => h (p (z,i))) := by
  let d := fun z i => h (p (z,i))
  have move (g : Equiv.Perm D) (v : Equiv.Perm Z) (u : Equiv.Perm E)
      (hm : Motion h w g v u) : Moves d g v := by
    intro z
    let m : Four → Four := fun i => (p.symm (u (p (z,i)))).2
    have e (i : Four) : p (v z,m i) = u (p (z,i)) := by
      have hv : w (u (p (z,i))) = v z := by rw [hm.point,hp]
      generalize hu : u (p (z,i)) = j at hv ⊢
      unfold m
      rw [hu,← hv]
      obtain ⟨⟨t,a⟩,rfl⟩ := p.surjective j
      simp [hp]
    have hi : Function.Injective m := by
      intro i j he
      have a : u (p (z,i)) = u (p (z,j)) := by rw [← e,← e,he]
      exact congrArg Prod.snd (p.injective (u.injective a))
    refine ⟨Equiv.ofBijective m (Finite.injective_iff_bijective.mp hi),fun i => ?_⟩
    change h (p (v z,m i)) = g (h (p (z,i)))
    rw [e,hm.group]
  constructor
  · intro a b
    obtain ⟨g,v,u,hm,he⟩ := act.blocks a b
    exact ⟨g,v,move g v u hm,he⟩
  · intro a b
    obtain ⟨g,v,u,hm,he⟩ := act.points a b
    exact ⟨g,v,move g v u hm,he⟩
  · intro f hf
    apply act.joins f
    intro i j he
    obtain ⟨⟨z,k⟩,rfl⟩ := p.surjective i
    obtain ⟨⟨y,l⟩,rfl⟩ := p.surjective j
    rw [hp,hp] at he
    subst y
    exact hf z k l

variable [Fintype E]

theorem number_ports (four : ∀ z, (univ.filter fun i => w i = z).card = 4) :
    ∃ p : Z × Four ≃ E, ∀ z i, w (p (z,i)) = z := by
  have eq (z : Z) : Fintype.card Four = Fintype.card {i // w i = z} := by
    rw [Fintype.card_subtype,four]
    simp [Four]
  let q := fun z => Fintype.equivOfCardEq (eq z)
  let p : Z × Four → E := fun x => (q x.1 x.2).val
  have hp (z i) : w (p (z,i)) = z := (q z i).property
  have hi : Function.Injective p := by
    rintro ⟨z,i⟩ ⟨y,j⟩ e
    have t : z = y := by rw [← hp z i,e,hp]
    subst y
    exact Prod.ext rfl ((q z).injective (Subtype.ext e))
  have hs : Function.Surjective p := by
    intro i
    obtain ⟨j,hj⟩ := (q (w i)).surjective ⟨i,rfl⟩
    exact ⟨(w i,j),congrArg Subtype.val hj⟩
  exact ⟨Equiv.ofBijective p ⟨hi,hs⟩,hp⟩

variable [Fintype Z] [Fintype D] [Nonempty D]

theorem external_ports (act : Action h w) (four : ∀ z, (univ.filter fun i => w i = z).card = 4)
    (cnt : ∀ a, 8 ≤ (univ.filter fun i => h i = a).card ∧ Even (univ.filter fun i => h i = a).card) :
    ∃ F, Links h w F := by
  by_cases n : 2 ≤ Fintype.card D
  · obtain ⟨p,hp⟩ := number_ports w four
    let d := fun z i => h (p (z,i))
    have act' : SymmetricPorts d := relabel h w p hp act
    have e (a : D) : ∑ z, tally d {a} z = (univ.filter fun i => h i = a).card := by
      have hh := Equiv.sum_comp p (fun i => if h i = a then 1 else (0 : ℕ))
      rw [Fintype.sum_prod_type,sum_boole,Nat.cast_id] at hh
      simp only [tally_sum,mem_singleton,d]
      exact hh
    obtain ⟨k,b,ge,deg,ok⟩ := split_regular d act' (Classical.arbitrary D) n
      (fun a => by rw [e]; exact (cnt a).1) (fun a => by rw [e]; exact (cnt a).2)
    exact connected_pins d b h w p p.injective hp (fun _ _ => rfl) ge n deg ok
  · have : Subsingleton D := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨∅,by simp,by simp,by simp,fun _ _ a b => by rw [Subsingleton.elim a b]⟩




end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E : Type} [Fintype E] (l r : E → A)

structure Respects (g : Equiv.Perm A) (u : Equiv.Perm E) : Prop where
  left : ∀ i, l (u i) = g (l i)
  right : ∀ i, r (u i) = g (r i)

structure Region : Prop where
  sep : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true)
  unique : ∀ i j, l i = l j → r i = r j → i = j
  deg : ∀ x, (sites l r x).card = 4
  con : ConnectedOn l r univ
  move : ∀ i x, ∃ g u, Respects l r g u ∧ (l (u i) = x ∨ r (u i) = x)

omit [Fintype E] in
theorem separated (c : A → Bool) (a : ∀ i, c (l i) = false) (b : ∀ i, c (r i) = true) :
    ∀ i, l i ≠ r i := by
  intro i e
  have := a i
  rw [e,b] at this
  contradiction

theorem Region.ne (h : Region l r) : ∀ i, l i ≠ r i := by
  obtain ⟨c,a,b⟩ := h.sep
  exact separated l r c a b

def cuts (s : Finset A) := (boundary l r s).card
def inside (s : Finset A) := univ.filter (fun i => l i ∈ s ∧ r i ∈ s)

theorem cuts_count (s : Finset A) :
    cuts l r s = ∑ i, if ¬(l i ∈ s ↔ r i ∈ s) then 1 else 0 := by
  rw [sum_boole,Nat.cast_id]
  rfl

theorem cuts_move (s : Finset A) {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) :
    cuts l r (s.image g) = cuts l r s := by
  rw [cuts_count,cuts_count,← Equiv.sum_comp u (fun i => if ¬(l i ∈ s.image g ↔ r i ∈ s.image g)
    then 1 else (0 : ℕ))]
  exact sum_congr rfl fun i _ => by simp only [h.left,h.right,in_image]

theorem cut_volume (h : Region l r) (s : Finset A) :
    cuts l r s + 2 * (inside l r s).card = s.card * 4 := by
  have eq : ∑ x ∈ s, (sites l r x).card = s.card * 4 := by simp [h.deg]
  have se (x : A) : (sites l r x).card = ∑ i, if l i = x ∨ r i = x then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  have each (i : E) (x : A) :
      (if l i = x ∨ r i = x then 1 else (0:ℕ)) =
      (if l i = x then 1 else 0) + (if r i = x then 1 else 0) := by
    have := Region.ne l r h i
    split_ifs <;> grind
  have ie : (inside l r s).card = ∑ i, if l i ∈ s ∧ r i ∈ s then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
    rfl
  simp_rw [se] at eq
  rw [sum_comm] at eq
  rw [← eq,cuts_count,ie,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp_rw [each i]
  rw [sum_add_distrib]
  by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;> simp [a,b,eq_comm]

theorem small_inside (h : Region l r) (s : Finset A) :
    4 * (inside l r s).card ≤ s.card * s.card := by
  obtain ⟨c,cl,cr⟩ := h.sep
  let L := s.filter (fun x => c x = false)
  let R := s.filter (fun x => ¬c x = false)
  have size : L.card + R.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun x => c x = false)
  have ub : (inside l r s).card ≤ L.card * R.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun i => (l i,r i))
    · intro i hi
      obtain ⟨a,b⟩ := (mem_filter.mp hi).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨a,cl i⟩,mem_filter.mpr ⟨b,by simp [cr]⟩⟩
    · exact fun i _ j _ e => h.unique i j (congrArg Prod.fst e) (congrArg Prod.snd e)
  rw [← size]
  nlinarith [sq_nonneg ((L.card:ℤ)-R.card)]

theorem nonsmall (h : Region l r) {s : Finset A} (large : 2 ≤ s.card) (low : cuts l r s ≤ 4) :
    5 ≤ s.card := by
  have e := cut_volume l r h s
  have u := small_inside l r h s
  by_contra! h'
  interval_cases s.card <;> omega



variable [Fintype A]

theorem cut_rule : CutRule (cuts l r) := by
  constructor
  · intro s
    unfold cuts
    have e : boundary l r sᶜ = boundary l r s := by
      ext i
      simp only [mem_boundary,mem_compl]
      tauto
    rw [e]
  · intro s t
    simp_rw [cuts_count]
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases a : l i ∈ s <;> by_cases b : r i ∈ s <;>
      by_cases c : l i ∈ t <;> by_cases f : r i ∈ t <;> simp [a,b,c,f]

theorem positive_cut (h : Region l r) {s : Finset A} (ok : Proper s) :
    (boundary l r s).Nonempty := by
  by_contra bad
  let f : A → Bit := fun x => if x ∈ s then 1 else 0
  have he (i : E) (_ : i ∈ (univ : Finset E)) : f (l i) = f (r i) := by
    have e : l i ∈ s ↔ r i ∈ s := by
      by_contra n
      exact bad ⟨i,(mem_boundary _ _).mpr n⟩
    simp [f,e]
  obtain ⟨x,hx⟩ := ok.1
  obtain ⟨y,hy⟩ := ok.2
  have := h.con f he x y
  simp [f,hx,mem_compl.mp hy] at this

theorem exit_everywhere (h : Region l r) {s : Finset A} (m : Minimal (cuts l r) 2 s)
    (big : 5 ≤ s.card) : s.card ≤ cuts l r s := by
  have ok : Proper s := wide_one.mp ⟨le_trans (by decide) m.good.1,le_trans (by decide) m.good.2⟩
  obtain ⟨i,hi⟩ := positive_cut l r h ok
  have edge := (mem_boundary l r).mp hi
  let pt := fun j => if l j ∈ s then l j else r j
  have cover : s ⊆ (boundary l r s).image pt := by
    intro x hx
    obtain ⟨g,u,hu,hit⟩ := h.move i x
    have dis : s = s.image g ∨ Disjoint s (s.image g) := by
      exact or_iff_not_imp_left.mpr (m.disjoint (cut_rule l r) (by omega)
        (card_image_of_injective _ g.injective) (cuts_move _ _ s hu))
    have no : ¬(l (u i) ∈ s ∧ r (u i) ∈ s) := by
      rintro ⟨a,b⟩
      rw [hu.left] at a
      rw [hu.right] at b
      rcases dis with e|e
      · rw [e,in_image] at a b
        exact edge (iff_of_true a b)
      · exact edge (iff_of_false (fun p => disjoint_left.mp e a (mem_image_of_mem _ p))
          (fun p => disjoint_left.mp e b (mem_image_of_mem _ p)))
    refine mem_image.mpr ⟨u i,(mem_boundary _ _).mpr ?_,?_⟩
    · grind
    · unfold pt
      split_ifs <;> grind
  exact (card_le_card cover).trans card_image_le

theorem strict_cut (h : Region l r) {t : Finset A} (ht : Wide 2 t) :
    5 ≤ cuts l r t := by
  obtain ⟨s,m⟩ := minimal_exists (cuts l r) ht
  apply le_trans _ (m.cost _ ht)
  by_contra! low
  have big := nonsmall l r h m.good.1 (by omega)
  exact (not_le_of_gt low) (big.trans (exit_everywhere l r h m big))

theorem super_of_region (h : Region l r) : Super l r := by
  refine ⟨fun s hs => ?_,fun _ a b => strict_cut _ _ h ⟨a,b⟩⟩
  have hl := (wide_one.mpr hs).1
  have hr := (wide_one.mpr hs).2
  rcases Nat.eq_or_lt_of_le hl with e|a
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e.symm
    rw [single_site _ _ (Region.ne _ _ h),h.deg]
  rcases Nat.eq_or_lt_of_le hr with e|b
  · obtain ⟨x,hx⟩ := card_eq_one.mp e.symm
    change 4 ≤ cuts l r s
    rw [← (cut_rule l r).sym s,hx,cuts,single_site _ _ (Region.ne _ _ h),h.deg]
  exact le_trans (by decide) (strict_cut _ _ h ⟨a,b⟩)




end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E D Z : Type} [Fintype E] [Nonempty E]

theorem supported_path [DecidableEq E] (l r : E → A) (b : Balanced l r)
    (link : ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → ∀ i j, f (l i) = f (l j))
    (Γ : SimpleGraph E) (adj : ∀ a i j, Touch l r i a → Touch l r j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  let P := fun x => ∃ i, Touch l r i x
  let L : E → Subtype P := fun i => ⟨l i,i,.inl rfl⟩
  let R : E → Subtype P := fun i => ⟨r i,i,.inr rfl⟩
  have extend (f : Subtype P → Bit) : ∃ g : A → Bit, ∀ x : Subtype P, g x.val = f x :=
    ⟨Function.extend Subtype.val f (fun _ => 0),Subtype.val_injective.extend_apply _ _⟩
  have bal : Balanced L R := by
    intro f
    obtain ⟨g,hg⟩ := extend f
    have le (i : E) : f (L i) = g (l i) := (hg (L i)).symm
    have re (i : E) : f (R i) = g (r i) := (hg (R i)).symm
    simp_rw [le,re]
    exact b g
  have con : Linked L R := by
    intro f he
    obtain ⟨g,hg⟩ := extend f
    have e (i : E) : g (l i) = g (r i) := (hg (L i)).trans ((he i).trans (hg (R i)).symm)
    have rep (x : Subtype P) : ∃ i, f x = g (l i) := by
      obtain ⟨i,hi⟩ := x.property
      refine ⟨i,(hg x).symm.trans ?_⟩
      rcases hi with a|a
      · rw [← a]
      · rw [← a,e]
    intro x y
    obtain ⟨i,hi⟩ := rep x
    obtain ⟨j,hj⟩ := rep y
    exact hi.trans ((link g e i j).trans hj.symm)
  obtain ⟨x,s,hs,hn,hc⟩ := euler con bal
  have pt (i : E) (a : Subtype P) (h : Touch L R i a) : Touch l r i a.val := by
    rcases h with rfl|rfl
    · exact .inl rfl
    · exact .inr rfl
  exact path_of_order s (List.ne_nil_of_mem (hc (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a.val i j (pt i a hi) (pt j a hj)) hn) hn hc

def triple (l r : E → A) (w : E → Z) (i : E) : A ⊕ Z → Prop :=
  Sum.elim (Touch l r i) (fun z => w i = z)

abbrev Fiber {X : Type} (q : X → D) (a : D) := {i : X // q i = a}
def restrictTo {X : Type} (h : E → D) (a : D) (f : E → X) : Fiber h a → X := fun i => f i.val

variable [Fintype D] (l r : E → A) (h : E → D) (w : E → Z)

theorem glue_path [DecidableEq E] {F : Finset E} (links : Links h w F)
    (surj : Function.Surjective h)
    (loc : ∀ a, ∃ x y, Local (restrictTo h a l) (restrictTo h a r)
      (F.subtype (fun i => h i = a)) x y)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  choose x y good using loc
  let X := fun i => x (h i) ⟨i,rfl⟩
  let Y := fun i => y (h i) ⟨i,rfl⟩
  have ex (a : D) (i : Fiber h a) : X i.val = x a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have ey (a : D) (i : Fiber h a) : Y i.val = y a i := by
    rcases i with ⟨i,rfl⟩
    rfl
  have hit (i : E) : Touch l r i (X i) ∧ Touch l r i (Y i) :=
    (good (h i)).1 ⟨i,rfl⟩
  have eq (i : E) (hi : i ∈ F) : X i = Y i :=
    (good (h i)).2.1 ⟨i,rfl⟩ (by simpa)
  let L : E → A ⊕ Z := fun i => .inl (X i)
  let R : E → A ⊕ Z := fun i => if i ∈ F then .inr (w i) else .inl (Y i)
  have bal : Balanced L R := by
    intro f
    let u := fun a => f (.inl a)
    let v := fun z => f (.inr z)
    let cost := fun i => if i ∈ F then u (X i) else u (X i) + u (Y i)
    have each (i) : f (L i) + f (R i) = cost i + (if i ∈ F then v (w i) else 0) := by
      by_cases hh : i ∈ F <;> simp [L,R,cost,u,v,hh]
    have zero (a : D) : ∑ i : Fiber h a, cost i.val = 0 := by
      simpa only [cost,ex,ey,mem_subtype] using (good a).2.2.1 u
    simp_rw [each]
    rw [sum_add_distrib,← Fintype.sum_fiberwise h cost,← sum_filter]
    simp only [zero,sum_const_zero,filter_mem_eq_inter,univ_inter,links.bal,add_zero]
  have con : ∀ f : A ⊕ Z → Bit, (∀ i, f (L i) = f (R i)) → ∀ i j, f (L i) = f (L j) := by
    intro f hf
    let u := fun a => f (.inl a)
    have e (i : E) : u (X i) = u (Y i) := by
      by_cases hi : i ∈ F
      · rw [eq i hi]
      · simpa only [L,R,if_neg hi] using hf i
    choose t ht using surj
    let g : D → Bit := fun a => f (L (t a))
    have same (i : E) : f (L i) = g (h i) := by
      have hh (a : D) (j : Fiber h a) : u (x a j) = u (y a j) := by rw [← ex,← ey,e]
      have he := (good (h i)).2.2.2 u (hh _) ⟨i,rfl⟩ ⟨t (h i),ht _⟩
      rw [← ex,← ex] at he
      exact he
    have gx (i : E) (hi : i ∈ F) : g (h i) = f (.inr (w i)) := by
      rw [← same,hf]
      simp only [R,if_pos hi]
    have a := links.conn g (fun i hi j hj hw => by rw [gx i hi,gx j hj,hw])
    exact fun i j => (same i).trans ((a _ _).trans (same j).symm)
  have touch (p : A ⊕ Z) (i : E) (ht : Touch L R i p) : triple l r w i p := by
    rcases ht with e|e
    · rw [← e]
      exact (hit _).1
    rw [← e]
    unfold R
    split
    · exact rfl
    · exact (hit _).2
  exact supported_path L R bal con Γ (fun p i j hi hj => adj p i j (touch _ _ hi) (touch _ _ hj))


end Gillibert.Relief
end
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

variable {A E Z : Type} (l r : E → A)

def coincide : Setoid A where
  r x y := ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → f x = f y
  iseqv := ⟨fun _ _ _ => rfl,fun h f hf => (h f hf).symm,
    fun h j f hf => (h f hf).trans (j f hf)⟩

abbrev Zone := Quotient (coincide l r)

local instance (priority := high) : DecidableEq (Zone l r) := fun _ _ => Classical.propDecidable _

def q : A → Zone l r := Quotient.mk _
def mark (i : E) := q l r (l i)

theorem q_eq {x y : A} :
    q l r x = q l r y ↔ ∀ f : A → Bit, (∀ i, f (l i) = f (r i)) → f x = f y :=
  Quotient.eq

theorem q_mark (i : E) : q l r (r i) = mark l r i :=
  (q_eq l r).mpr fun _ e => (e i).symm

theorem incident {i : E} {x : A} (h : Touch l r i x) : q l r x = mark l r i := by
  rcases h with rfl|rfl
  · rfl
  exact q_mark l r _

def induce {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) : Equiv.Perm (Zone l r) :=
  Quotient.congr g (by
    intro x y
    constructor
    · intro he f hf
      apply he (fun z => f (g z))
      intro i
      rw [← h.left,← h.right]
      exact hf _
    · intro he f hf
      have hh (i : E) : f (g.symm (l i)) = f (g.symm (r i)) := by
        obtain ⟨j,rfl⟩ := u.surjective i
        simp only [h.left,h.right,Equiv.symm_apply_apply,hf]
      have ht := he (fun z => f (g.symm z)) hh
      simpa using ht)

theorem mark_move {g : Equiv.Perm A} {u : Equiv.Perm E} (h : Respects l r g u) (i : E) :
    mark l r (u i) = induce l r h (mark l r i) := by
  unfold mark
  rw [h.left]
  rfl

variable (a : Zone l r)

abbrev members := Fiber (q l r) a
abbrev indices := Fiber (mark l r) a

def leftIn (i : indices l r a) : members l r a := ⟨l i.val,i.property⟩
def rightIn (i : indices l r a) : members l r a := ⟨r i.val,(q_mark _ _ _).trans i.property⟩

theorem inside_con (f : members l r a → Bit)
    (hf : ∀ i, f (leftIn l r a i) = f (rightIn l r a i)) :
    ∀ x y, f x = f y := by
  let g : A → Bit := fun x => if h : q l r x = a then f ⟨x,h⟩ else 0
  have e (i : E) : g (l i) = g (r i) := by
    by_cases h : mark l r i = a
    · have h1 : q l r (l i) = a := h
      have h2 := (q_mark l r i).trans h
      simp only [g,dif_pos h1,dif_pos h2]
      exact hf ⟨i,h⟩
    · have h1 : ¬q l r (l i) = a := h
      have h2 : ¬q l r (r i) = a := by rw [q_mark]; exact h
      simp only [g,dif_neg h1,dif_neg h2]
  intro x y
  have eq := (q_eq _ _).mp (x.property.trans y.property.symm) g e
  simpa only [g,dif_pos x.property,dif_pos y.property] using eq


theorem inside_move
    (move : ∀ i x, ∃ g u, Respects l r g u ∧ Touch l r (u i) x) (i : indices l r a) (x : members l r a) :
    ∃ g u, Respects (leftIn l r a) (rightIn l r a) g u ∧
      (leftIn l r a (u i) = x ∨ rightIn l r a (u i) = x) := by
  obtain ⟨g,u,hu,hit⟩ := move i.val x.val
  let v := induce l r hu
  have fixed : v a = a := by
    calc
      _ = v (mark l r i.val) := congrArg v i.property.symm
      _ = _ := ((mark_move l r hu _).symm.trans (incident _ _ hit).symm).trans x.property
  have fix (y) : y = a ↔ v y = a :=
    ⟨fun e => (congrArg v e).trans fixed,fun e => v.injective (e.trans fixed.symm)⟩
  have ga (x : A) : q l r x = a ↔ q l r (g x) = a := fix _
  have ua (j : E) : mark l r j = a ↔ mark l r (u j) = a := by
    rw [mark_move l r hu]
    exact fix _
  refine ⟨g.subtypeEquiv ga,u.subtypeEquiv ua,
    ⟨fun j => Subtype.ext (hu.left j.val),fun j => Subtype.ext (hu.right j.val)⟩,?_⟩
  exact hit.imp Subtype.ext Subtype.ext

variable [Fintype E]

theorem inside_deg (deg : ∀ x, (sites l r x).card = 4) (x : members l r a) :
    (sites (leftIn l r a) (rightIn l r a) x).card = 4 := by
  have he : sites (leftIn l r a) (rightIn l r a) x =
      (sites l r x.val).subtype (fun i => mark l r i = a) := by
    ext i
    simp only [mem_sites,mem_subtype,Subtype.ext_iff,leftIn,rightIn]
  rw [he,card_subtype,filter_eq_self.mpr,deg]
  exact fun i hi => (incident l r ((mem_sites l r).mp hi)).symm.trans x.property



variable (w : E → Z)

structure Layers : Prop where
  sep : ∃ c : A → Bool, (∀ i, c (l i) = false) ∧ (∀ i, c (r i) = true)
  unique : ∀ i j, l i = l j → r i = r j → i = j
  deg : ∀ x, (sites l r x).card = 4
  four : ∀ z, (univ.filter fun i => w i = z).card = 4
  move : ∀ i x, ∃ g u, ∃ v : Equiv.Perm Z, Respects l r g u ∧ (∀ e, w (u e) = v (w e)) ∧ Touch l r (u i) x
  transit : ∀ x y, ∃ g u, ∃ v : Equiv.Perm Z, Respects l r g u ∧ (∀ e, w (u e) = v (w e)) ∧ v x = y
  con : ∀ f : E → Bit, (∀ i j p, triple l r w i p → triple l r w j p → f i = f j) →
    ∀ i j, f i = f j

theorem zone_region (lay : Layers l r w) :
    Region (leftIn l r a) (rightIn l r a) := by
  obtain ⟨c,cl,cr⟩ := lay.sep
  refine ⟨⟨fun x => c x.val,fun i => cl _,fun i => cr _⟩,?_,inside_deg l r a lay.deg,
    fun f hf => inside_con l r a f (fun i => hf i (mem_univ i)),?_⟩
  · intro i j e f
    exact Subtype.ext (lay.unique i.val j.val (congrArg Subtype.val e) (congrArg Subtype.val f))
  · apply inside_move l r a
    intro i x
    obtain ⟨g,u,v,hu,_,he⟩ := lay.move i x
    exact ⟨g,u,hu,he⟩

theorem mark_onto (deg : ∀ x, (sites l r x).card = 4) :
    Function.Surjective (mark l r) := by
  intro b
  obtain ⟨x,hx⟩ := Quotient.exists_rep b
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (sites l r x).card by rw [deg]; decide)
  exact ⟨i,(incident l r ((mem_sites l r).mp hi)).symm.trans hx⟩

theorem zone_action (lay : Layers l r w) : Action (mark l r) w := by
  have surj := mark_onto l r lay.deg
  constructor
  · intro b c
    obtain ⟨i,rfl⟩ := surj b
    obtain ⟨x,rfl⟩ := Quotient.exists_rep c
    obtain ⟨g,u,v,hu,hw,ht⟩ := lay.move i x
    exact ⟨_,v,u,⟨mark_move l r hu,hw⟩,(mark_move l r hu i).symm.trans (incident l r ht).symm⟩
  · intro x y
    obtain ⟨g,u,v,hu,hw,ht⟩ := lay.transit x y
    exact ⟨_,v,u,⟨mark_move l r hu,hw⟩,ht⟩
  · intro f he b c
    obtain ⟨i,rfl⟩ := surj b
    obtain ⟨j,rfl⟩ := surj c
    refine lay.con (fun u => f (mark l r u)) ?_ i j
    rintro u v (x|z) hu hv
    · exact congrArg f ((incident l r hu).symm.trans (incident l r hv))
    · exact he _ _ (Eq.trans hu (Eq.symm hv))



theorem enough_indices [Fintype A] [Nonempty A] (h : Region l r) :
    8 ≤ Fintype.card E ∧ Even (Fintype.card E) := by
  have eq := double_total l r (Region.ne l r h) h.deg
  have ub := small_inside l r h univ
  have all : inside l r univ = univ := by ext; simp [inside]
  rw [all,card_univ,card_univ] at ub
  have pos := Fintype.card_pos (α := A)
  have size : 8 ≤ Fintype.card A := by
    apply le_of_mul_le_mul_left _ pos
    rw [mul_comm]
    omega
  exact ⟨by omega,Fintype.card A,by omega⟩

theorem zone_count [Fintype A] (lay : Layers l r w) :
    8 ≤ (univ.filter fun i => mark l r i = a).card ∧ Even (univ.filter fun i => mark l r i = a).card := by
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  have e := enough_indices _ _ (zone_region l r a w lay)
  rw [Fintype.card_subtype] at e
  exact e

theorem zone_pick [Fintype A] (lay : Layers l r w) {F : Finset E} (links : Links (mark l r) w F) :
    ∃ x y, Local (restrictTo (mark l r) a l) (restrictTo (mark l r) a r)
      (F.subtype (fun i => mark l r i = a)) x y := by
  have reg := zone_region l r a w lay
  have : Nonempty (members l r a) := nonempty_subtype.mpr (Quotient.exists_rep a)
  have : Nonempty (indices l r a) := nonempty_subtype.mpr (mark_onto l r lay.deg a)
  let T := F.subtype fun i => mark l r i = a
  obtain ⟨x,y,h,fx,bal,conn⟩ := local_of_super _ _ (super_of_region _ _ reg) (Region.ne _ _ reg) T
    (by unfold T; rw [card_subtype]; exact links.few a)
    (by unfold T; rw [card_subtype]; exact links.par a)
  have sub (i : indices l r a) (z : members l r a)
      (hz : Touch (leftIn l r a) (rightIn l r a) i z) :
      Touch (restrictTo (mark l r) a l) (restrictTo (mark l r) a r) i z.val :=
    hz.imp (congrArg Subtype.val) (congrArg Subtype.val)
  exact ⟨fun i => (x i).val,fun i => (y i).val,fun i => ⟨sub i _ (h i).1,sub i _ (h i).2⟩,
    fun i hi => congrArg Subtype.val (fx i hi),fun f => bal (fun z => f z.val),
    fun f => conn (fun z => f z.val)⟩

theorem three_layers [Fintype A] [Fintype Z] [Nonempty E] [DecidableEq E] (lay : Layers l r w)
    (Γ : SimpleGraph E) (adj : ∀ p i j, triple l r w i p → triple l r w j p → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ : Fintype (Zone l r) := Fintype.ofFinite _
  have : Nonempty (Zone l r) := ⟨mark l r (Classical.arbitrary E)⟩
  obtain ⟨F,links⟩ := external_ports _ _ (zone_action l r w lay) lay.four (fun a => zone_count l r a w lay)
  exact glue_path l r _ w links (mark_onto _ _ lay.deg) (fun a => zone_pick l r a w lay links) Γ adj




end Gillibert.Relief
end
end

section
/- Right translation preserves the coset incidence structure.  A canonical
worst obstruction in the linear selection theorem is therefore invariant. -/
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
open Module Finset
noncomputable section

variable {G : Type} [Group G] {S : Set G}

def hit (v : Vertex G S) (x : G) : Prop := point v.1 x = v

theorem hit_iff {v : Vertex G S} {x : G} :
    hit v x ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s,a⟩ := v
  simp [hit,point]

theorem hit_adj (x : G) (v w : Vertex G S) (hv : hit v x) (hw : hit w x) (h : v ≠ w) :
    (gGraph G S).Adj v w := by
  refine ⟨?_,x,hit_iff.mp hv,hit_iff.mp hw⟩
  exact fun eq => h ((show point v.1 x = v from hv).symm.trans
    ((congrArg (fun s : S => point s x) eq).trans hw))

theorem point_translate {s : S} {x y : G} (g : G) (hxy : point s x = point s y) :
    point s (x*g) = point s (y*g) := by
  rw [pt_eq] at hxy ⊢
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using hxy

def translate (g : G) (v : Vertex G S) : Vertex G S :=
  point v.1 ((pt_covers v).choose * g)

theorem translate_hit (g : G) {v : Vertex G S} {x : G} (hx : hit v x) :
    hit (translate g v) (x*g) := by
  exact point_translate g ((show point v.1 x = v from hx).trans (pt_covers v).choose_spec.symm)

theorem translate_injective (g : G) :
    Function.Injective (translate g : Vertex G S → Vertex G S) := by
  have inv : Function.LeftInverse (translate g⁻¹) (translate g : Vertex G S → Vertex G S) := by
    intro v
    obtain ⟨x,hx⟩ := pt_covers v
    have hu := translate_hit g⁻¹ (translate_hit g (v := v) (x := x) hx)
    change point v.1 (x*g*g⁻¹) = translate g⁻¹ (translate g v) at hu
    rw [mul_inv_cancel_right,hx] at hu
    exact hu.symm
  exact inv.injective

def shift (g : G) : Signals G ≃ₗ[Bit] Signals G :=
  LinearEquiv.funCongrLeft Bit (Bool → Bit) (Equiv.mulRight g)

theorem crossed [Fintype (Vertex G S)] {U : Space (Signals G)} {v : Vertex G S} :
    v ∈ seen kernels (admissible hit) U ↔
      ∃ x y, hit v x ∧ hit v y ∧ ∃ f ∈ U, ∃ b, f x b ≠ f y b := by
  rw [mem_seen]
  constructor
  · rintro ⟨⟨b,x,y⟩,⟨hx,hy⟩,hu⟩
    refine ⟨x,y,hx,hy,?_⟩
    by_contra hn
    apply hu
    intro f hf
    exact Classical.byContradiction fun h => hn ⟨f,hf,b,h⟩
  · rintro ⟨x,y,hx,hy,f,hf,b,hb⟩
    exact ⟨(b,x,y),⟨hx,hy⟩,fun h => hb (h hf)⟩

def Stable (U : Space (Signals G)) : Prop :=
  ∀ (g : G) (f : Signals G), f ∈ U → (fun x => f (x*g)) ∈ U

theorem stable_of_max [Fintype (Vertex G S)]
    {m : ℕ} {U : Space (Signals G)}
    (hb : Bound kernels (admissible (hit (G := G) (S := S))) m)
    (hu : Tight kernels (admissible (hit (G := G) (S := S))) m U)
    (hc : ∀ W, Tight kernels (admissible (hit (G := G) (S := S))) m W → W ≤ U) :
    Stable U := by
  intro g f hf
  let W := U.map (shift g).toLinearMap
  have dim : finrank Bit U = finrank Bit W :=
    (Submodule.equivMapOfInjective (shift g).toLinearMap (shift g).injective U).finrank_eq
  have le : (seen kernels (admissible (hit (G := G) (S := S))) W).card ≤
            (seen kernels (admissible (hit (G := G) (S := S))) U).card := by
    apply Finset.card_le_card_of_injOn (translate g) _ (translate_injective g).injOn
    intro v hv
    obtain ⟨x,y,hx,hy,_,⟨p,hp,rfl⟩,b,hn⟩ := crossed.mp hv
    exact crossed.mpr ⟨_,_,translate_hit g hx,translate_hit g hy,p,hp,b,hn⟩
  have hw : Tight kernels (admissible (hit (G := G) (S := S))) m W := by
    have := hb W
    unfold Tight at *
    omega
  exact hc W hw (show (fun x => f (x*g)) ∈ W from ⟨f,hf,rfl⟩)

def constGroup {U : Space (Signals G)} (hs : Stable U) : Subgroup G where
  carrier := {x | ∀ f ∈ U, f x = f 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro x y hx hy f hf
    have h := hx _ (hs y f hf)
    simpa only [one_mul] using h.trans (by simpa only [one_mul] using hy f hf)
  inv_mem' := by
    intro x hx f hf
    have h := hx _ (hs x⁻¹ f hf)
    simpa only [one_mul,mul_inv_cancel] using h.symm

theorem const_right {U : Space (Signals G)} (hs : Stable U)
    {x y : G} (h : y * x⁻¹ ∈ constGroup hs) {f : Signals G} (hf : f ∈ U) :
    f y = f x := by
  have hh := h _ (hs x f hf)
  simpa only [one_mul,inv_mul_cancel_right] using hh

theorem crossing_outside [Fintype (Vertex G S)]
    {U : Space (Signals G)} (hs : Stable U) (v : Vertex G S)
    (hv : (v.1 : G) ∉ constGroup hs) :
    v ∈ seen kernels (admissible hit) U := by
  apply crossed.mpr
  obtain ⟨x,hx⟩ := pt_covers v
  let s : G := v.1
  have hx' : hit v (s*x) := by
    refine Eq.trans ?_ hx
    apply Eq.symm
    rw [pt_eq,mul_inv_cancel_right]
    exact Subgroup.mem_zpowers _
  refine ⟨s*x,x,hx',hx,?_⟩
  by_contra hn
  apply hv
  intro f hf
  ext b
  have he : (fun y => f (y*x⁻¹)) (s*x) b = (fun y => f (y*x⁻¹)) x b :=
    Classical.byContradiction fun ne => hn ⟨_,hs x⁻¹ f hf,b,ne⟩
  simpa only [mul_inv_cancel_right,mul_inv_cancel] using he

/-- Connectivity forces every subgroup containing S to be the full group. -/
theorem generated_by (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (H : Subgroup G) (hsub : S ⊆ H) : H = ⊤ := by
  let good := fun v : Vertex G S => ∀ x, hit v x → x ∈ H
  have extend : ∀ v x, hit v x → x ∈ H → good v := by
    intro v x hx hx' y hy
    have hxy := (pt_eq v.1 x y).mp
      ((show point v.1 x = v from hx).trans (show point v.1 y = v from hy).symm)
    have h' : y * x⁻¹ ∈ H := (Subgroup.zpowers_le.mpr (hsub v.1.property)) hxy
    simpa using H.mul_mem h' hx'
  have walk : ∀ {u v}, (gGraph G S).Walk u v → good u → good v := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons u w v h _ ih =>
      intro hu
      obtain ⟨_,x,hx,hy⟩ := h
      exact ih (extend w x (hit_iff.mpr hy) (hu x (hit_iff.mpr hx)))
  let s : S := ⟨hs.choose,hs.choose_spec⟩
  apply top_unique
  intro x _
  obtain ⟨p⟩ := hc.preconnected (point s 1) (point s x)
  exact walk p (extend _ 1 rfl H.one_mem) x rfl

end
end Gillibert.Clique
end

section
open scoped Classical
open Gillibert.Clique Finset Module
noncomputable section
namespace Gillibert.Relief

open OMA.S_gillibert_ggraph_lovasz Gillibert.Core
variable {G : Type} [Group G] {S : Set G} {K : Subgroup G}

variable (tr : Transversal S K)

include tr in
theorem any_layer (x : G) (v : Vertex G S) :
    ∃! k : K, hit v (x*k) := by
  obtain ⟨h,hh,y,hy,hx⟩ := transversal_mul tr v.1 x
  obtain ⟨a,ha⟩ := pt_covers v
  obtain ⟨b,hb,eq⟩ := tr.cover v.1 a
  have rel (k : K) : point v.1 (y*k) = point v.1 (x*k) := by
    rw [pt_eq,← hx,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,mul_inv_cancel_right]
    exact hh
  refine ⟨⟨y⁻¹*b,K.mul_mem (K.inv_mem hy) hb⟩,?_,?_⟩
  · unfold hit
    dsimp only
    have r' := rel ⟨y⁻¹*b,K.mul_mem (K.inv_mem hy) hb⟩
    dsimp only at r'
    rw [← r',mul_inv_cancel_left,eq,ha]
  · intro j hj
    have e : y*j = b := tr.unique v.1 (K.mul_mem hy j.property) hb
      ((rel j).trans (Eq.trans hj (eq.trans ha).symm))
    exact Subtype.ext (show (j : G) = y⁻¹*b by rw [← e,inv_mul_cancel_left])

def slot (tr : Transversal S K) (x : G) (v : Vertex G S) : K := (any_layer tr x v).choose

theorem slot_hit (x : G) (v : Vertex G S) : hit v (x * slot tr x v) :=
  (any_layer tr x v).choose_spec.1

theorem slot_eq (x : G) (v : Vertex G S) (k : K) :
    slot tr x v = k ↔ hit v (x*k) := by
  constructor
  · rintro rfl
    exact slot_hit tr _ _
  · exact fun h => ((any_layer tr x v).choose_spec.2 k h).symm

theorem slot_translate (x : G) (v : Vertex G S) (j : K) :
    slot tr x (translate j v) = slot tr x v * j := by
  rw [slot_eq,Subgroup.coe_mul,← mul_assoc]
  exact translate_hit _ (slot_hit tr x v)

theorem slot_degree [Finite G] [Fintype (Vertex G S)] (count : Nat.card S = 4) (x : G) (k : K) :
    (univ.filter fun i => slot tr x i = k).card = 4 := by
  let _ := Fintype.ofFinite S
  let f : S → Vertex G S := fun s => point s (x*k)
  have hi : Function.Injective f := fun _ _ e => congrArg Sigma.fst e
  have e : (univ.filter fun i => slot tr x i = k) = univ.image f := by
    ext v
    rw [mem_filter,mem_image,slot_eq]
    constructor
    · exact fun h => ⟨v.1,mem_univ _,h.2⟩
    · rintro ⟨s,_,rfl⟩
      exact ⟨mem_univ _,rfl⟩
  rw [e,card_image_of_injective _ hi,card_univ,← Nat.card_eq_fintype_card,count]



theorem three_disjoint [Finite G] (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G))) (s t : S) (ne : s ≠ t)
    {g : G} (hs : g ∈ Subgroup.zpowers (s:G)) (ht : g ∈ Subgroup.zpowers (t:G)) : g = 1 := by
  by_contra ng
  have gen (a : S) (ha : g ∈ Subgroup.zpowers (a:G)) :
      Subgroup.zpowers g = Subgroup.zpowers (a:G) := by
    have ne1 : orderOf g ≠ 1 := fun e => ng (orderOf_eq_one_iff.mp e)
    have div : orderOf g ∣ 3 := (ord a) ▸ orderOf_dvd_of_mem_zpowers ha
    have o := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp div).resolve_left ne1
    exact Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr ha)
      (by rw [Nat.card_zpowers,Nat.card_zpowers,o,ord])
  exact ne (inj ((gen s hs).symm.trans (gen t ht)))

theorem hit_twice [Finite G] (ord : ∀ s : S, orderOf (s : G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s : G)))
    {i j : Vertex G S} {x y : G} (ne : x ≠ y) (a : hit i x) (b : hit j x)
    (c : hit i y) (d : hit j y) : i = j := by
  by_cases h : i.1 = j.1
  · exact Eq.trans (Eq.symm a) ((congrArg (fun s : S => point s x) h).trans b)
  have he := three_disjoint ord inj _ _ h ((pt_eq _ _ _).mp (Eq.trans a (Eq.symm c)))
    ((pt_eq _ _ _).mp (Eq.trans b (Eq.symm d)))
  exact (ne (mul_inv_eq_one.mp he).symm).elim



include tr in
theorem layers_exist (s : S) (ord : orderOf (s : G) = 3) :
    (∀ k j : K, (1:G)*k ≠ (s:G)*j) ∧
    ∀ g : G, ∃ k : K, g = (1:G)*k ∨ g = (s:G)*k ∨ g = (s:G)⁻¹*k := by
  constructor
  · intro k j eq
    rw [one_mul] at eq
    have e : point s (j : G) = point s (k : G) := by
      rw [pt_eq,eq,mul_inv_cancel_right]
      exact Subgroup.mem_zpowers _
    have same := tr.unique _ j.property k.property e
    rw [same] at eq
    have : (1:G) = (s:G) := mul_right_cancel ((one_mul _).trans eq)
    have no : (s:G) ≠ 1 := fun h => by rw [h,orderOf_one] at ord; omega
    exact no this.symm
  · intro g
    obtain ⟨h,hh,k,hk,e⟩ := transversal_mul tr s g
    refine ⟨⟨k,hk⟩,?_⟩
    have pow : (s:G)^3 = 1 := by rw [← ord]; exact pow_orderOf_eq_one _
    rcases Two.mem_three pow hh with rfl|rfl|rfl
    · exact .inl e.symm
    · exact .inr (.inl e.symm)
    · exact .inr (.inr e.symm)


end Gillibert.Relief
end
end

section
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two Equiv Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c d : S}
variable [Fintype (Vertex G S)] [Fintype G]

theorem same_count (vt : IsVertexTransitive (gGraph G S))
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d) :
    (tagged a b c).card = (tagged a b d).card := by
  have eq := anchor_uniform vt c d
  rw [anchor_count ac.symm bc.symm cd ab ad bd (by intro t; have := all t; tauto),
    anchor_count ad.symm bd.symm cd.symm ab ac bc (by intro t; have := all t; tauto),
    spin c a b,spin d a b,spin c a d,spin d a c,spin c b d,spin d b c,flip a d c,flip b d c] at eq
  omega

def stars (a b c : S) : Finset (Triple G S) :=
  univ.image fun x : G => (point a x,point b x,point c x)

theorem stars_le (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : stars a b c ⊆ tagged a b c := by
  intro t ht
  obtain ⟨x,_,rfl⟩ := mem_image.mp ht
  exact mem_filter.mpr ⟨mem_triangles.mpr ⟨adj_pt a b x ab,adj_pt b c x bc,
    adj_pt c a x ac.symm⟩,rfl,rfl,rfl⟩

omit [Fintype (Vertex G S)] in
theorem stars_card (ord : ∀ s : S, orderOf (s:G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G))) (ab : a ≠ b) (c : S) :
    (stars a b c).card = Fintype.card G := by
  rw [stars,card_image_of_injective,card_univ]
  intro x y he
  have ea : point a x = point a y := congrArg Prod.fst he
  have eb : point b x = point b y := congrArg (fun t => t.2.1) he
  have eq := Relief.three_disjoint ord inj a b ab
    ((pt_eq _ _ _).mp ea) ((pt_eq _ _ _).mp eb)
  exact (mul_inv_eq_one.mp eq).symm

theorem rich_relates
    (_ab : a ≠ b) (_ac : a ≠ c) (_bc : b ≠ c) (rich : Fintype.card G < (tagged a b c).card) :
    Relates a b c := by
  have no : ¬ tagged a b c ⊆ stars a b c := by
    intro sub
    exact rich.not_ge ((card_le_card sub).trans (card_image_le.trans (card_univ.le)))
  obtain ⟨⟨u,v,w⟩,ht,absent⟩ := not_subset.mp no
  obtain ⟨tri,ha,hb,hc⟩ := mem_filter.mp ht
  obtain ⟨uv,vw,wu⟩ := mem_triangles.mp tri
  change u.1 = a at ha
  change v.1 = b at hb
  change w.1 = c at hc
  subst a b c
  obtain ⟨_,p,pu,pv⟩ := uv
  have pu := (Core.pt_rep_iff u p).mpr pu
  have pv := (Core.pt_rep_iff v p).mpr pv
  obtain ⟨_,q,qv,qw⟩ := vw
  have qv := (Core.pt_rep_iff v q).mpr qv
  have qw := (Core.pt_rep_iff w q).mpr qw
  obtain ⟨_,r,rw',ru⟩ := wu
  have rw' := (Core.pt_rep_iff w r).mpr rw'
  have ru := (Core.pt_rep_iff u r).mpr ru
  have noStar (x : G) (a : point u.1 x = u) (b : point v.1 x = v) (c : point w.1 x = w) :
      False := absent (mem_image.mpr ⟨x,mem_univ _,Prod.ext a (Prod.ext b c)⟩)
  refine ⟨r*p⁻¹,(pt_eq _ _ _).mp (pu.trans ru.symm),
    p*q⁻¹,(pt_eq _ _ _).mp (qv.trans pv.symm),?_,?_,?_,?_⟩
  · intro eq
    exact noStar p pu pv ((mul_inv_eq_one.mp eq) ▸ rw')
  · intro eq
    exact noStar p pu pv ((mul_inv_eq_one.mp eq).symm ▸ qw)
  · rw [←mul_assoc,inv_mul_cancel_right]
    exact (pt_eq _ _ _).mp (qw.trans rw'.symm)
  · rw [←mul_assoc,inv_mul_cancel_right]
    intro eq
    exact noStar q ((mul_inv_eq_one.mp eq) ▸ ru) qv qw

theorem rich_path
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (ord : ∀ s : S, orderOf (s:G) = 3)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (all : ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d)
    (rich : Fintype.card G < (tagged a b c).card) :
    ∃ (i j : Vertex G S) (p : (gGraph G S).Walk i j), p.IsHamiltonian := by
  have abd := same_count vt ab ac ad bc bd cd all
  have acd := same_count vt ac ab ad bc.symm cd bd (by intro t; have := all t; tauto)
  have bcd := same_count vt bc ab.symm bd ac.symm cd ad (by intro t; have := all t; tauto)
  refine relations_path hc vt (fun s => by rw [← ord s,pow_orderOf_eq_one])
    a b c d ab all (rich_relates ab ac bc rich) (rich_relates ab ad bd ?_)
    (rich_relates ac ad cd ?_) (rich_relates bc bd cd ?_)
  · rwa [← abd]
  · rwa [← acd,flip a c b]
  · rwa [← bcd,← spin a b c]

end
end Gillibert.Mosaic
end

section
/-! An additional triangle settles the four-tag, order-three case. -/
namespace Gillibert.Mosaic
open OMA.S_gillibert_ggraph_lovasz Gillibert.Two Equiv Finset
open scoped Classical
noncomputable section

theorem fourth {S : Type} [Finite S] (n : Nat.card S = 4) {a b c : S}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ d : S, a ≠ d ∧ b ≠ d ∧ c ≠ d ∧ ∀ t : S, t = a ∨ t = b ∨ t = c ∨ t = d := by
  let _ := Fintype.ofFinite S
  have u : (univ : Finset S).card = 4 := by rw [card_univ,← Nat.card_eq_fintype_card,n]
  have lt : ({a,b,c} : Finset S).card < (univ : Finset S).card := by simp [ab,ac,bc,u]
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [mem_insert,mem_singleton,not_or] at hd
  refine ⟨d,Ne.symm hd.1,Ne.symm hd.2.1,Ne.symm hd.2.2,?_⟩
  have eq : ({a,b,c,d} : Finset S) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by simp [ab,ac,bc,u,Ne.symm hd.1,Ne.symm hd.2.1,Ne.symm hd.2.2])
  intro t
  have mem : t ∈ ({a,b,c,d} : Finset S) := by rw [eq]; exact mem_univ _
  simpa using mem

theorem extra_four {G : Type} [Group G] {S : Set G} [Finite G]
    (hc : (gGraph G S).Connected) (vt : IsVertexTransitive (gGraph G S))
    (four : Nat.card S = 4) (ord : ∀ s : S, orderOf (s:G) = 3)
    (inj : Function.Injective (fun s : S => Subgroup.zpowers (s:G)))
    (u v w : Vertex G S) (uv : (gGraph G S).Adj u v) (vw : (gGraph G S).Adj v w)
    (wu : (gGraph G S).Adj w u)
    (absent : ¬∃ x : G, point u.1 x = u ∧ point v.1 x = v ∧ point w.1 x = w) :
    ∃ (i j : Vertex G S) (p : (gGraph G S).Walk i j), p.IsHamiltonian := by
  have : Finite (Vertex G S) := finite_vertex
  let _ := Fintype.ofFinite (Vertex G S)
  let _ := Fintype.ofFinite G
  obtain ⟨d,ad,bd,cd,all⟩ := fourth four uv.1 wu.1.symm vw.1
  apply rich_path hc vt ord uv.1 wu.1.symm ad vw.1 bd cd all
  rw [← stars_card ord inj uv.1 w.1]
  apply card_lt_card
  refine ⟨stars_le uv.1 wu.1.symm vw.1,?_⟩
  intro le
  have h : (u,v,w) ∈ tagged u.1 v.1 w.1 :=
    mem_filter.mpr ⟨mem_triangles.mpr ⟨uv,vw,wu⟩,rfl,rfl,rfl⟩
  obtain ⟨x,_,eq⟩ := mem_image.mp (le h)
  exact absent ⟨x,congrArg Prod.fst eq,congrArg (fun t => t.2.1) eq,
    congrArg (fun t => t.2.2) eq⟩


end
end Gillibert.Mosaic
end

open OMA.S_gillibert_ggraph_lovasz Gillibert
open scoped Classical Pointwise

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro G grp fin S
  dsimp only
  intro hc vt four ord inj bad
  by_contra no
  apply bad
  intro u v w uv vw wu
  by_contra hx
  apply no
  apply Mosaic.extra_four hc vt four ord inj u v w uv vw wu
  rintro ⟨x,a,b,c⟩
  exact hx ⟨x,(Core.pt_rep_iff u x).mp a,(Core.pt_rep_iff v x).mp b,(Core.pt_rep_iff w x).mp c⟩

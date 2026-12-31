import OMAReductions.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1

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
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section
abbrev F := ZMod 2

abbrev Vectors (E : Type) := E → F
abbrev Code (E : Type) := Submodule F (Vectors E)

theorem twice (x : F) : x+x=0 := by
  rw [← two_mul,show (2 : F) = 0 by decide,zero_mul]

theorem casesF (x : F) : x=0 ∨ x=1 :=
  (show ∀ y : F, y=0 ∨ y=1 by decide) x

/- A parity map which is identically zero outside B needs at most
  |B|−1 checks, since their sum is zero. -/
theorem rank_of_checks {P E U : Type} [Fintype P] [Fintype E]
    [AddCommGroup U] [Module F U] [Finite U]
    (M : U →ₗ[F] Vectors P) (j : U →ₗ[F] Vectors E) (inj : Function.Injective j)
    (B : Finset P) (ne : B.Nonempty) (C : Code E)
    (sub : ∀ u, M u = 0 → j u ∈ C)
    (off : ∀ u v, v ∉ B → M u v = 0)
    (tot : ∀ u, ∑ v, M u v = 0) :
    finrank F U + 1 ≤ B.card + finrank F C := by
  obtain ⟨p,hp⟩ := ne
  let k : U →ₗ[F] (↥(B.erase p) → F) := LinearMap.pi fun v =>
    (LinearMap.proj (φ := fun _ : P => F) v.val).comp M
  have eq (u : U) (hu : k u = 0) : M u = 0 := by
    have away (x : P) (nx : x ≠ p) : M u x = 0 := by
      by_cases hx : x ∈ B
      · exact congrFun hu (⟨x,mem_erase.mpr ⟨nx,hx⟩⟩ : ↥(B.erase p))
      exact off u x hx
    funext x
    by_cases nx : x = p
    · subst x
      have h := sum_erase_add univ (M u) (mem_univ p)
      rw [sum_eq_zero (fun y hy => away y (mem_erase.mp hy).1),zero_add,tot] at h
      exact h
    exact away x nx
  have h : finrank F k.ker ≤ finrank F C := by
    let l := LinearMap.codRestrict C (j.comp k.ker.subtype)
      (fun z => sub z.val (eq _ z.property))
    exact LinearMap.finrank_le_finrank_of_injective (f:=l)
      (fun x y h => Subtype.ext (inj (congrArg Subtype.val h)))
  have l := Submodule.finrank_le k.range
  rw [finrank_pi,Fintype.card_coe,card_erase_of_mem hp] at l
  have := k.finrank_range_add_finrank_ker
  have := Finset.card_pos.mpr (show B.Nonempty from ⟨p,hp⟩)
  omega

variable {E : Type} [Fintype E]

/-- Binary assignments on a finite subfamily, extended by zeros. -/
def extend (B : Finset E) : (↥B → F) →ₗ[F] Vectors E where
  toFun x e := if h : e ∈ B then x ⟨e,h⟩ else 0
  map_add' x y := by funext e; by_cases h : e ∈ B <;> simp [h]
  map_smul' t x := by funext e; by_cases h : e ∈ B <;> simp [h]

omit [Fintype E] in
theorem extend_inj (B : Finset E) : Function.Injective (extend B) := by
  intro u v h
  funext e
  simpa [extend,e.property] using congrFun h e.val

omit [Fintype E] in
theorem extend_zero (B : Finset E) (x : ↥B → F) (e : E) (he : e ∉ B) :
    extend B x e = 0 := by simp [extend,he]

/-- Fixing one coordinate to zero costs at most one dimension. -/
theorem drop (C D : Code E) (e : E)
    (h : ∀ x, x ∈ C → x e = 0 → x ∈ D) :
    finrank F C ≤ finrank F D + 1 := by
  let k := (LinearMap.proj (φ := fun _ : E => F) e).comp C.subtype
  have a : finrank F k.ker ≤ finrank F D := by
    let l := LinearMap.codRestrict D (C.subtype.comp k.ker.subtype)
      (fun z => h z.val.val z.val.property z.property)
    exact LinearMap.finrank_le_finrank_of_injective (f:=l)
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : D => z.val) h)))
  have b := Submodule.finrank_le k.range
  rw [finrank_self] at b
  have := k.finrank_range_add_finrank_ker
  omega



end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

structure Mesh (I : P → E → Prop) : Prop where
  two : ∀ e, (univ.filter fun p => I p e).card = 2
  three : ∀ p, (univ.filter fun e => I p e).card = 3

variable (I : P → E → Prop)

def row (p : P) := univ.filter (I p)
def tips (e : E) := univ.filter (fun p => I p e)
def part (B : Finset E) (p : P) := B.filter (I p)
def points (B : Finset E) := univ.filter fun p => 0 < (part I B p).card
def branch (B : Finset E) := univ.filter fun p => (part I B p).card = 3

omit [Fintype P] in
@[simp] theorem mem_row (p : P) (e : E) : e ∈ row I p ↔ I p e := by simp [row]
omit [Fintype E] in
@[simp] theorem mem_tips (p : P) (e : E) : p ∈ tips I e ↔ I p e := by simp [tips]

def checks : Vectors E →ₗ[F] Vectors P where
  toFun x p := ∑ e ∈ row I p, x e
  map_add' x y := by funext p; simp [sum_add_distrib]
  map_smul' t x := by funext p; simp [mul_sum]

def code (B : Finset E) : Code E where
  carrier := {u | (∀ e ∉ B, u e = 0) ∧ checks I u = 0}
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    exact ⟨fun e he => by simp [hx e he,hy e he],by rw [map_add,ex,ey,add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl,map_zero _⟩
  smul_mem' := by
    rintro t x ⟨hx,ex⟩
    exact ⟨fun e he => by simp [hx e he],by rw [map_smul,ex,smul_zero]⟩

omit [Fintype P] in
theorem mem_code {B : Finset E} {u : Vectors E} :
    u ∈ code I B ↔ (∀ e ∉ B, u e = 0) ∧ checks I u = 0 := Iff.rfl

omit [Fintype P] in
theorem mono_code {B D : Finset E} (s : B ⊆ D) : code I B ≤ code I D := by
  intro u hu
  obtain ⟨a,b⟩ := (mem_code I).mp hu
  exact ⟨fun e he => a e (fun h => he (s h)),b⟩

omit [Fintype P] in
theorem local_checks (B : Finset E) {u : Vectors E} (h : ∀ e ∉ B, u e = 0) (p : P) :
    checks I u p = ∑ e ∈ part I B p, u e := by
  symm
  apply sum_subset (show part I B p ⊆ row I p from fun e he =>
    (mem_row I _ _).mpr (mem_filter.mp he).2)
  exact fun e he hn => h e fun a => hn (mem_filter.mpr ⟨a,(mem_row I _ _).mp he⟩)

theorem part_three (h : Mesh I) (B : Finset E) (p : P) : (part I B p).card ≤ 3 := by
  have t : part I B p ⊆ row I p := fun e he => (mem_row I _ _).mpr (mem_filter.mp he).2
  exact le_trans (card_le_card t) (h.three p).le

theorem all_checks (h : Mesh I) (u : Vectors E) : ∑ p, checks I u p = 0 := by
  change ∑ p, ∑ e ∈ row I p, u e = 0
  simp only [row,sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [← sum_filter,sum_const,h.two,two_smul,twice]

theorem balance (h : Mesh I) (B : Finset E) :
    ∑ p, (part I B p).card = B.card * 2 := by
  simp only [part,card_filter]
  rw [sum_comm]
  have z (e : E) : (∑ p, if I p e then 1 else 0 : ℕ) = 2 := by
    rw [← card_filter,h.two]
  simp [z]

theorem enough (h : Mesh I) (B : Finset E) (A : Finset P) (ne : A.Nonempty)
    (sub : points I B ⊆ A) :
    B.card + 1 ≤ A.card + finrank F (code I B) := by
  let f := (checks I).comp (extend B)
  have off : ∀ u v, v ∉ A → f u v = 0 := by
    intro u v hv
    have d : (part I B v).card = 0 := Nat.eq_zero_of_not_pos fun pos =>
      hv (sub (mem_filter.mpr ⟨mem_univ _,pos⟩))
    change checks I (extend B u) v = 0
    rw [local_checks I B (extend_zero B u),card_eq_zero.mp d,sum_empty]
  have t := rank_of_checks f (extend B) (extend_inj B) A ne (code I B)
    (fun u hu => ⟨extend_zero B u,hu⟩) off (fun u => all_checks I h _)
  rwa [finrank_pi,Fintype.card_coe] at t


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable (I : P → E → Prop)

def Live (B : Finset E) := ∀ e ∈ B, ∃ u ∈ code I B, u e ≠ 0

def label (B : Finset E) (e : E) : Dual F (code I B) :=
  (LinearMap.proj (φ := fun _ : E => F) e).comp (code I B).subtype

omit [Fintype P] in
theorem live_label {B : Finset E} (live : Live I B) {e : E} (he : e ∈ B) :
    label I B e ≠ 0 := by
  obtain ⟨u,hu,ne⟩ := live _ he
  intro h
  exact ne (LinearMap.congr_fun h (⟨u,hu⟩ : code I B))

omit [Fintype P] in
theorem erase_rank (B : Finset E) (e : E) :
    finrank F (code I B) ≤ finrank F (code I (B.erase e)) + 1 := by
  apply drop _ _ e
  intro x hx ex
  obtain ⟨a,b⟩ := (mem_code I).mp hx
  refine ⟨?_,b⟩
  intro f hf
  by_cases d : f = e
  · exact d.symm ▸ ex
  exact a f (fun m => hf (mem_erase.mpr ⟨d,m⟩))

omit [Fintype P] in
theorem thin (B : Finset E) (k : ℕ) (pos : 0 < k) (lb : k ≤ finrank F (code I B)) :
    ∃ D ⊆ B, D.Nonempty ∧ finrank F (code I D) = k ∧ Live I D := by
  let T := {D // D ⊆ B ∧ k ≤ finrank F (code I D)}
  have : Nonempty T := ⟨B,Subset.rfl,lb⟩
  obtain ⟨⟨D,s,b⟩,best⟩ := Finite.exists_min (fun x : T => x.val.card)
  have cut {e : E} (he : e ∈ D) : finrank F (code I (D.erase e)) < k := by
    by_contra! h
    exact (not_le_of_gt (card_erase_lt_of_mem he))
      (best ⟨D.erase e,(erase_subset e D).trans s,h⟩)
  have ne : D.Nonempty := by
    by_contra! h
    have z : code I D = ⊥ := by
      apply le_bot_iff.mp
      intro x hx
      change x = 0
      exact funext fun e => ((mem_code I).mp hx).1 e (by simp [h])
    have := Submodule.finrank_eq_zero.mpr z
    omega
  obtain ⟨f,hf⟩ := ne
  refine ⟨D,s,⟨f,hf⟩,?_,?_⟩
  · have := cut hf
    have := erase_rank I D f
    omega
  intro e he
  by_contra! h
  have sm : code I D ≤ code I (D.erase e) := by
    intro x hx
    obtain ⟨a,c⟩ := (mem_code I).mp hx
    refine ⟨?_,c⟩
    intro u hu
    by_cases d : u = e
    · subst u; exact h x hx
    exact a _ (fun m => hu (mem_erase.mpr ⟨d,m⟩))
  exact (not_le_of_gt (cut he)) (b.trans (Submodule.finrank_mono sm))

variable {I} {B : Finset E}

omit [Fintype P] in
theorem Live.no_leaf (live : Live I B) (p : P) : (part I B p).card ≠ 1 := by
  intro eq
  obtain ⟨e,he⟩ := card_eq_one.mp eq
  have m : e ∈ B := (mem_filter.mp (show e ∈ part I B p by rw [he];simp)).1
  obtain ⟨u,hu,ne⟩ := live _ m
  obtain ⟨a,b⟩ := (mem_code I).mp hu
  have j := local_checks I B a p
  rw [b,he,sum_singleton] at j
  exact ne j.symm

theorem Live.count (live : Live I B) (h : Mesh I) :
    B.card * 2 = 2 * (points I B).card + (branch I B).card := by
  rw [← balance I h]
  simp only [points,branch,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have := part_three I h B p
  have := live.no_leaf p
  split_ifs <;> omega

theorem points_nonempty (h : Mesh I) (ne : B.Nonempty) : (points I B).Nonempty := by
  obtain ⟨e,he⟩ := ne
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (tips I e).card by rw [show (tips I e).card = 2 from h.two _];omega)
  exact ⟨p,mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨e,mem_filter.mpr ⟨he,(mem_tips I _ _).mp hp⟩⟩⟩⟩

theorem Live.four (live : Live I B) (h : Mesh I) (ne : B.Nonempty)
    (dim : finrank F (code I B) = 3) : (branch I B).card ≤ 4 := by
  have := live.count h
  have := enough I h B _ (points_nonempty h ne) Subset.rfl
  omega



end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable (I : P → E → Prop) (B : Finset E)

def types := B.image (label I B)

omit [Fintype P] in
theorem type_mem (e : E) (he : e ∈ B) : label I B e ∈ types I B :=
  mem_image_of_mem _ he

/-- Assign an arbitrary bit to each distinct edge evaluation in the code. -/
def paint : (↥(types I B) → F) →ₗ[F] Vectors E where
  toFun x e := if h : e ∈ B then x ⟨label I B e,type_mem I B e h⟩ else 0
  map_add' x y := by funext e; by_cases h : e ∈ B <;> simp [h]
  map_smul' t x := by funext e; by_cases h : e ∈ B <;> simp [h]

omit [Fintype P] in
theorem paint_inj : Function.Injective (paint I B) := by
  intro u v eq
  funext t
  obtain ⟨t,ht⟩ := t
  obtain ⟨e,he,rfl⟩ := mem_image.mp ht
  simpa [paint,he] using congrFun eq e

omit [Fintype P] in
theorem paint_zero (x : ↥(types I B) → F) (e : E) (he : e ∉ B) :
    paint I B x e = 0 := by simp [paint,he]

omit [Fintype P] in
theorem pair_label {p : P} {e f : E} (ne : e ≠ f) (pair : part I B p = {e,f}) :
    label I B e = label I B f := by
  apply LinearMap.ext
  intro x
  obtain ⟨a,b⟩ := (mem_code I).mp x.property
  have t := local_checks I B a p
  rw [b,pair,sum_insert (by simpa using ne),sum_singleton,Pi.zero_apply] at t
  exact add_right_cancel (t.symm.trans (twice (x.val f)).symm)

variable {I B}

/-- On all vertices of degree two the edge evaluations agree. Hence
  the only constraints on the new bits occur at branch vertices. -/
theorem Live.away (live : Live I B) (h : Mesh I) (x : ↥(types I B) → F) (p : P)
    (hp : p ∉ branch I B) : checks I (paint I B x) p = 0 := by
  rw [local_checks I B (paint_zero I B x)]
  have l := part_three I h B p
  have j := live.no_leaf p
  have n : (part I B p).card ≠ 3 := fun e => hp (mem_filter.mpr ⟨mem_univ _,e⟩)
  rcases show (part I B p).card = 0 ∨ (part I B p).card = 2 by omega with small|pair
  · rw [card_eq_zero.mp small,sum_empty]
  obtain ⟨e,f,ne,eq⟩ := card_eq_two.mp pair
  have r := pair_label I B ne eq
  have he : e ∈ B := (mem_filter.mp (show e ∈ part I B p by rw [eq];simp)).1
  have hf : f ∈ B := (mem_filter.mp (show f ∈ part I B p by rw [eq];simp)).1
  have t : paint I B x e = paint I B x f := by
    simp only [paint,LinearMap.coe_mk,AddHom.coe_mk,dif_pos he,dif_pos hf]
    exact congrArg x (Subtype.ext r)
  rw [eq,sum_insert (by simpa using ne),sum_singleton,t,twice]

theorem Live.six (live : Live I B) (h : Mesh I) (ne : B.Nonempty)
    (dim : finrank F (code I B) = 3) : (types I B).card ≤ 6 := by
  obtain ⟨A,ha,s,m⟩ : ∃ A : Finset P, A.Nonempty ∧ branch I B ⊆ A ∧ A.card ≤ 4 := by
    by_cases v : (branch I B).Nonempty
    · exact ⟨_,v,Subset.rfl,live.four h ne dim⟩
    obtain ⟨p,hp⟩ := points_nonempty h ne
    exact ⟨{p},singleton_nonempty _,by rw [not_nonempty_iff_eq_empty.mp v];simp,by simp⟩
  have eq := rank_of_checks ((checks I).comp (paint I B)) (paint I B) (paint_inj I B)
    A ha (code I B) (fun u hu => ⟨paint_zero I B u,hu⟩)
    (fun u v hv => live.away h u v fun w => hv (s w)) (fun u => all_checks I h _)
  rw [finrank_pi,Fintype.card_coe] at eq
  omega

theorem Live.absent (live : Live I B) (h : Mesh I) (ne : B.Nonempty)
    (dim : finrank F (code I B) = 3) :
    ∃ a : Dual F (code I B), a ≠ 0 ∧ ∀ e ∈ B, a ≠ label I B e := by
  have : Finite (Dual F (code I B)) := Finite.of_injective
    (fun a : Dual F (code I B) => fun x => a x)
    (fun _ _ h => LinearMap.ext (congrFun h))
  let _ := Fintype.ofFinite (Dual F (code I B))
  have card : Fintype.card (Dual F (code I B)) = 8 := by
    rw [Module.card_eq_pow_finrank (K:=F),Subspace.dual_finrank_eq,dim,show Fintype.card F = 2 from ZMod.card _]
    decide
  have lt : (insert 0 (types I B)).card < (univ : Finset (Dual F (code I B))).card := by
    rw [card_univ,card]
    have := live.six h ne dim
    have := card_insert_le 0 (types I B)
    omega
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨a,fun e => ha (mem_insert.mpr (.inl e)),fun x hx d =>
    ha (mem_insert.mpr (.inr (d.symm ▸ type_mem I B x hx)))⟩


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

section
variable {U : Type} [AddCommGroup U] [Module F U] {a b : Dual F U}

theorem some_one (ha : a ≠ 0) : ∃ v, a v = 1 := by
  by_contra! h
  exact ha (LinearMap.ext (fun v => (casesF (a v)).resolve_right (h v)))

theorem some_shift (hb : b ≠ 0) (ne : a ≠ b) : ∃ v, a v = 0 ∧ b v = 1 := by
  obtain ⟨x,hx⟩ := some_one hb
  rcases casesF (a x) with h|h
  · exact ⟨_,h,hx⟩
  have q : ∃ u, a u ≠ b u := by
    by_contra! he
    exact ne (LinearMap.ext he)
  obtain ⟨y,hy⟩ := q
  rcases casesF (a y) with l|l
  · exact ⟨_,l,(casesF (b y)).resolve_left (fun g => hy (l.trans g.symm))⟩
  have m := (casesF (b y)).resolve_right (fun g => hy (l.trans g.symm))
  exact ⟨y+x,by rw [map_add,l,h,twice],by rw [map_add,m,hx,zero_add]⟩

theorem half (Q : Finset U) (t : U) (flip : a t = 1)
    (stable : ∀ u ∈ Q, u+t ∈ Q) :
    2 * (∑ u ∈ Q, if a u = 1 then 1 else 0 : ℕ) = Q.card := by
  let f := fun u => if a u = 1 then 1 else (0 : ℕ)
  have sw : ∑ u ∈ Q, f (u+t) = ∑ u ∈ Q, f u := by
    refine sum_bij' (fun u _ => u+t) (fun u _ => u+t) stable stable ?_ ?_ (fun _ _ => rfl)
    all_goals
      intro u _
      have d : t+t=0 := by
        rw [← one_smul F t,← add_smul,twice,zero_smul]
      rw [add_assoc,d,add_zero]
  have val (u : U) : f u + f (u+t) = 1 := by
    rcases casesF (a u) with h|h <;> simp [f,map_add,h,flip,twice]
  change 2 * ∑ u ∈ Q, f u = _
  rw [two_mul]
  exact (congrArg (fun z => ∑ u ∈ Q, f u + z) sw.symm).trans (by
    simp only [← sum_add_distrib,val,sum_const,smul_eq_mul,mul_one])

end

/-- The lower bound on lengths is stated in terms of even edge sets. -/
def AtLeast (I : P → E → Prop) (g : ℕ) :=
  ∀ x : Vectors E, checks I x = 0 → x ≠ 0 →
    g ≤ (univ.filter fun e => x e = 1).card

variable {I : P → E → Prop} {B : Finset E} {g : ℕ}

omit [Fintype P] in
theorem AtLeast.weight (h : AtLeast I g) (x : code I B) (ne : x ≠ 0) :
    g ≤ ∑ e ∈ B, if label I B e x = 1 then 1 else (0 : ℕ) := by
  obtain ⟨a,b⟩ := (mem_code I).mp x.property
  have w := h x.val b (fun d => ne (Subtype.ext d))
  apply w.trans
  rw [card_filter]
  exact (sum_subset (subset_univ B) (fun e _ he => by
    change (if x.val e = 1 then 1 else (0:ℕ)) = 0
    simp [a e he])).ge

omit [Fintype P] in
theorem Live.two_weight (live : Live I B) (h : AtLeast I g)
    (dim : finrank F (code I B) = 2) : 3*g ≤ B.card*2 := by
  have sz : Fintype.card (code I B) = 4 := by
    rw [Module.card_eq_pow_finrank (K:=F),dim,show Fintype.card F = 2 from ZMod.card _]; decide
  let f (x : code I B) := ∑ e ∈ B, if label I B e x = 1 then 1 else (0 : ℕ)
  have lb : 3*g ≤ ∑ x, f x := by
    rw [← sum_erase_add _ _ (mem_univ (0 : code I B)),
      show f 0 = 0 by simp [f],add_zero]
    have w := sum_le_sum (s := univ.erase (0 : code I B)) (f := fun _ => g) (g := f)
      (fun x hx => h.weight x (mem_erase.mp hx).1)
    simpa [sum_const,card_erase_of_mem,sz] using w
  have eq (e : E) (he : e ∈ B) :
      ∑ x, (if label I B e x = 1 then 1 else (0 : ℕ)) = 2 := by
    obtain ⟨t,ht⟩ := some_one (live_label I live he)
    have w := half univ t ht (fun _ _ => mem_univ _)
    rw [card_univ,sz] at w
    omega
  apply lb.trans
  unfold f
  rw [sum_comm,sum_congr rfl eq,sum_const,smul_eq_mul]


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable {I : P → E → Prop} {B : Finset E} {g : ℕ}

/-- A rank three cycle support has at least twice as many edges as
  a shortest cycle. Average the four words outside the kernel of an
  omitted direction in its dual. -/
theorem Live.three_weight (live : Live I B) (h : AtLeast I g) (m : Mesh I)
    (ne : B.Nonempty) (dim : finrank F (code I B) = 3) : 2*g ≤ B.card := by
  obtain ⟨a,ha,miss⟩ := live.absent m ne dim
  let Q := univ.filter fun x => a x = 1
  have sz : Q.card = 4 := by
    obtain ⟨y,hy⟩ := some_one ha
    have d := half univ y hy (fun _ _ => mem_univ _)
    rw [← card_filter,card_univ,Module.card_eq_pow_finrank (K:=F),
      dim,show Fintype.card F = 2 from ZMod.card _] at d
    change (univ.filter fun x => a x = 1).card = 4
    omega
  have eq (e : E) (he : e ∈ B) :
      ∑ x ∈ Q, (if label I B e x = 1 then 1 else (0 : ℕ)) = 2 := by
    obtain ⟨t,ht,ht'⟩ := some_shift (live_label I live he) (miss e he)
    have w := half Q t ht' (by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add,ht,add_zero,(mem_filter.mp hu).2]⟩)
    rw [sz] at w
    omega
  have l := sum_le_sum (s:=Q) (f:=fun _ => g)
    (g:=fun x => ∑ e ∈ B, if label I B e x = 1 then 1 else (0 : ℕ)) (by
      intro x hx
      apply h.weight
      have := (mem_filter.mp hx).2
      rintro rfl
      simp at this)
  rw [sum_const,smul_eq_mul,sz,sum_comm,sum_congr rfl eq,sum_const,smul_eq_mul] at l
  omega

omit [Fintype P] in
theorem AtLeast.some_weight (h : AtLeast I g) (d : 0 < finrank F (code I B)) :
    g ≤ B.card := by
  have ne : code I B ≠ ⊥ := fun s => (ne_of_gt d) (Submodule.finrank_eq_zero.mpr s)
  have ex : ∃ x : code I B, x ≠ 0 := by
    by_contra! h
    apply ne
    apply le_bot_iff.mp
    intro x hx
    exact congrArg (fun y : code I B => y.val) (h ⟨x,hx⟩)
  obtain ⟨x,hx⟩ := ex
  have := h.weight x hx
  rw [← card_filter] at this
  exact this.trans (card_filter_le _ _)

omit [Fintype P] in
theorem AtLeast.two (h : AtLeast I g) (d : 2 ≤ finrank F (code I B)) :
    3*g ≤ B.card*2 := by
  obtain ⟨D,s,_,dim,live⟩ := thin I B 2 (by decide) d
  exact (live.two_weight h dim).trans (Nat.mul_le_mul_right _ (card_le_card s))

theorem AtLeast.three (h : AtLeast I g) (m : Mesh I) (d : 3 ≤ finrank F (code I B))
    {A : Finset P} (ne : A.Nonempty) (sub : points I B ⊆ A) : 2*g ≤ A.card + 2 := by
  obtain ⟨D,s,dne,dim,live⟩ := thin I B 3 (by decide) d
  have t : points I D ⊆ points I B := by
    intro p hp
    obtain ⟨e,he⟩ := card_pos.mp (mem_filter.mp hp).2
    obtain ⟨ed,ep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨e,mem_filter.mpr ⟨s ed,ep⟩⟩⟩
  have := enough I m D A ne (t.trans sub)
  have := live.three_weight h m dne dim
  omega

/-- A side large enough to qualify for the restricted cut problem,
  but with a putative cut of size less than g, is too large to split
  into two nonqualifying pieces. -/
theorem AtLeast.large (h : AtLeast I g) (m : Mesh I) (g3 : 3 ≤ g)
    {A : Finset P} (lb : g ≤ A.card + 2) (sub : points I B ⊆ A)
    (small : 3 * A.card < 2 * B.card + g) :
    g ≤ A.card ∧ 2*g ≤ A.card + 5 := by
  have ne := card_pos.mp (show 0 < A.card by omega)
  have l := enough I m B A ne sub
  by_cases r : 3 ≤ finrank F (code I B)
  · have := h.three m r ne sub
    omega
  by_cases t : 2 ≤ finrank F (code I B)
  · have := h.two t
    omega
  have := h.some_weight (B:=B) (by omega)
  omega


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

variable (I : P → E → Prop)

def cuts (A : Finset P) := univ.filter fun e => (∃ p ∈ A, I p e) ∧ (∃ p ∉ A, I p e)
def cost (A : Finset P) := (cuts I A).card
def inside (A : Finset P) := univ.filter fun e => ∀ p, I p e → p ∈ A

theorem crossing {A : Finset P} {e : E} : e ∈ cuts I A ↔
    (∃ p ∈ A, I p e) ∧ (∃ p ∉ A, I p e) := by simp [cuts]

theorem mem_inside {A : Finset P} {e : E} : e ∈ inside I A ↔ ∀ p, I p e → p ∈ A := by
  simp [inside]

theorem points_in (A : Finset P) : points I (inside I A) ⊆ A := by
  intro p hp
  obtain ⟨e,he⟩ := card_pos.mp (mem_filter.mp hp).2
  obtain ⟨m,n⟩ := mem_filter.mp he
  exact (mem_inside I).mp m p n

theorem edge_cut (h : Mesh I) (e : E) : ∃ p q : P, p ≠ q ∧
    (∀ x, I x e ↔ x = p ∨ x = q) ∧
    (∀ A : Finset P, e ∈ inside I A ↔ p ∈ A ∧ q ∈ A) ∧
    (∀ A : Finset P, e ∈ cuts I A ↔ (p ∈ A ∧ q ∉ A) ∨ (q ∈ A ∧ p ∉ A)) := by
  obtain ⟨p,q,d,eq⟩ := card_eq_two.mp (show (tips I e).card = 2 from h.two _)
  have f (x : P) : I x e ↔ x = p ∨ x = q := by rw [← mem_tips I x e,eq];simp
  refine ⟨p,q,d,f,?_,?_⟩
  · intro A
    rw [mem_inside]
    constructor
    · exact fun g => ⟨g _ ((f p).mpr (.inl rfl)),g _ ((f q).mpr (.inr rfl))⟩
    · intro a x hx
      rcases (f x).mp hx with rfl|rfl
      · exact a.1
      · exact a.2
  intro A
  rw [crossing]
  simp only [f,and_or_left,exists_or,exists_eq_right]
  tauto

theorem metric (h : Mesh I) (A : Finset P) :
    3 * A.card = 2 * (inside I A).card + cost I A := by
  have t : 3 * A.card = ∑ p ∈ A, (row I p).card := by
    have d (p : P) : (row I p).card = 3 := h.three p
    simp [d,Nat.mul_comm]
  rw [t]
  have z (D : Finset E) : D.card = ∑ e, if e ∈ D then 1 else (0 : ℕ) := by
    rw [← card_filter]; simp
  simp only [row,card_filter]
  rw [sum_comm,z (inside _ _),cost,z (cuts _ _),mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  obtain ⟨p,q,pq,f,u,v⟩ := edge_cut I h e
  have eq : ∑ x ∈ A, (if I x e then 1 else (0 : ℕ)) =
      (if p ∈ A then 1 else 0) + (if q ∈ A then 1 else 0) := by
    have g (x : P) : (if I x e then 1 else (0 : ℕ)) =
        (if p = x then 1 else 0) + (if q = x then 1 else 0) := by
      by_cases a : x = p
      · subst x; simp [f,pq.symm]
      by_cases b : x = q
      · subst x; simp [f,pq]
      simp [f,a,b,Ne.symm a,Ne.symm b]
    simp [g,sum_add_distrib]
  simp only [eq,u,v]
  by_cases a : p ∈ A <;> by_cases b : q ∈ A <;> simp [a,b]

theorem symmetric (A : Finset P) : cost I Aᶜ = cost I A := by
  have eq : cuts I Aᶜ = cuts I A := by ext e;simp [crossing,and_comm]
  rw [cost,eq,cost]

theorem convex (h : Mesh I) (A B : Finset P) :
    cost I (A ∩ B) + cost I (A ∪ B) ≤ cost I A + cost I B := by
  have z (D : Finset P) : cost I D = ∑ e, if e ∈ cuts I D then 1 else (0 : ℕ) := by
    rw [← card_filter]; simp [cost]
  rw [z,z,z,z,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  obtain ⟨p,q,_,_,_,v⟩ := edge_cut I h e
  simp only [v,mem_inter,mem_union]
  by_cases a : p ∈ A <;> by_cases b : q ∈ A <;> by_cases c : p ∈ B <;>
    by_cases d : q ∈ B <;> simp [a,b,c,d]

theorem split_cost (h : Mesh I) (A B : Finset P) :
    cost I (A \ B) + cost I (B \ A) ≤ cost I A + cost I B := by
  have t := convex I h A Bᶜ
  rw [symmetric] at t
  have x : A ∩ Bᶜ = A \ B := by ext p;simp
  have y : A ∪ Bᶜ = (B \ A)ᶜ := by ext p;simp;tauto
  rw [x,y,symmetric] at t
  exact t



end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

def Eligible (g : ℕ) (A : Finset P) := g ≤ A.card + 2 ∧ g ≤ Aᶜ.card + 2

structure Atom (I : P → E → Prop) (g : ℕ) (A : Finset P) : Prop where
  bound : Eligible g A
  few : cost I A < g
  best : ∀ B, Eligible g B → cost I A ≤ cost I B
  min : ∀ B, Eligible g B → cost I B ≤ cost I A → A.card ≤ B.card

variable {I : P → E → Prop} {A B : Finset P} {g : ℕ}

theorem atom_of_bad (q : Eligible g A) (s : cost I A < g) :
    ∃ B, Atom I g B := by
  let T := {Z : Finset P // Eligible g Z}
  have : Nonempty T := ⟨A,q⟩
  obtain ⟨⟨U,hu⟩,lo⟩ := Finite.exists_min (fun Z : T => cost I Z.val)
  let W := {Z : Finset P // Eligible g Z ∧ cost I Z ≤ cost I U}
  have : Nonempty W := ⟨U,hu,le_rfl⟩
  obtain ⟨⟨V,hv,b⟩,m⟩ := Finite.exists_min (fun Z : W => Z.val.card)
  refine ⟨V,hv,lt_of_le_of_lt (b.trans (lo ⟨A,q⟩)) s,?_,?_⟩
  · exact fun C hc => b.trans (lo ⟨C,hc⟩)
  · exact fun C hc r => m ⟨C,hc,r.trans b⟩

theorem Atom.half (a : Atom I g A) : A.card ≤ Aᶜ.card := by
  have q : Eligible g Aᶜ := ⟨a.bound.2,by rw [compl_compl];exact a.bound.1⟩
  exact a.min _ q (symmetric I A).le

theorem Atom.large (a : Atom I g A) (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g) :
    g ≤ A.card ∧ 2*g ≤ A.card + 5 := by
  apply h.large m g3 a.bound.1 (points_in I A)
  rw [metric I m]
  exact Nat.add_lt_add_left a.few _

theorem Atom.inter (a : Atom I g A) (m : Mesh I)
    (card : A.card = B.card) (eq : cost I A = cost I B)
    (big : g ≤ (A ∩ B).card + 2) : A = B := by
  have l := a.half
  have d := card_union_add_card_inter A B
  have r := card_le_univ (A ∪ B)
  have x := card_le_card (inter_subset_left : A ∩ B ⊆ A)
  rw [card_compl] at l
  have ai : Eligible g (A ∩ B) := ⟨big,by rw [card_compl];omega⟩
  have au : Eligible g (A ∪ B) := ⟨by omega,by rw [card_compl];omega⟩
  have li := a.best _ au
  have c := convex I m A B
  have j := a.min _ ai (by omega)
  have f : A ∩ B = A := eq_of_subset_of_card_le inter_subset_left j
  exact eq_of_subset_of_card_le (f ▸ (inter_subset_right : A ∩ B ⊆ B)) card.ge

theorem Atom.diff (a : Atom I g A) (m : Mesh I)
    (card : A.card = B.card) (eq : cost I A = cost I B)
    (meet : (A ∩ B).Nonempty) : (A \ B).card + 2 < g := by
  by_contra! big
  have l := a.half
  have d : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter _ _
  have f : (B \ A).card + (A ∩ B).card = B.card := by
    rw [inter_comm,card_sdiff_add_card_inter]
  have lt := card_pos.mpr meet
  rw [card_compl] at l
  have ai : Eligible g (A \ B) := ⟨big,by rw [card_compl];omega⟩
  have au : Eligible g (B \ A) := ⟨by omega,by rw [card_compl];omega⟩
  have li := a.best _ au
  have c := split_cost I m A B
  have j := a.min _ ai (by omega)
  omega

theorem Atom.same (a : Atom I g A) (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g)
    (card : A.card = B.card) (eq : cost I A = cost I B)
    (meet : (A ∩ B).Nonempty) : A = B := by
  have := a.diff m card eq meet
  have := (a.large m h g3).2
  have d : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter _ _
  exact a.inter m card eq (by omega)


end
end Gillibert.Clique.Girth
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E]

def Conn (I : P → E → Prop) := ∀ A : Finset P, A.Nonempty → Aᶜ.Nonempty → 0 < cost I A
def Homogeneous (I : P → E → Prop) := ∀ p q : P, ∃ (f : P ≃ P) (u : E ≃ E),
  f p = q ∧ ∀ x e, I (f x) (u e) ↔ I x e

variable {I : P → E → Prop} {A : Finset P} {g : ℕ}

theorem perm_cuts (A : Finset P) (f : P ≃ P) (u : E ≃ E)
    (h : ∀ x e, I (f x) (u e) ↔ I x e) :
    (cuts I A).map u.toEmbedding = cuts I (A.map f.toEmbedding) := by
  ext e
  obtain ⟨e,rfl⟩ := u.surjective e
  change u.toEmbedding e ∈ _ ↔ _
  rw [mem_map',crossing,crossing]
  have sub (x : P) : f x ∈ A.map f.toEmbedding ↔ x ∈ A := mem_map' _
  constructor
  · rintro ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩
    exact ⟨⟨_,(sub x).mpr hx,(h x e).mpr a⟩,⟨_,fun w => hy ((sub y).mp w),(h y e).mpr b⟩⟩
  rintro ⟨⟨x,hx,a⟩,⟨y,hy,b⟩⟩
  obtain ⟨x,rfl⟩ := f.surjective x
  obtain ⟨y,rfl⟩ := f.surjective y
  exact ⟨⟨x,(sub x).mp hx,(h x e).mp a⟩,⟨y,fun w => hy ((sub y).mpr w),(h y e).mp b⟩⟩

theorem Atom.every (a : Atom I g A) (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g)
    (vt : Homogeneous I) (conn : Conn I) :
    ∀ q ∈ A, ∃ e ∈ cuts I A, I q e := by
  have b := a.bound
  have ne : A.Nonempty := card_pos.mp (by have := b.1;omega)
  have no : Aᶜ.Nonempty := card_pos.mp (by have := b.2;omega)
  obtain ⟨e,he⟩ := card_pos.mp (conn A ne no)
  obtain ⟨p,hp,t⟩ := ((crossing I).mp he).1
  intro q hq
  obtain ⟨f,u,eq,r⟩ := vt p q
  have key := perm_cuts A f u r
  have w : A = A.map f.toEmbedding := by
    refine a.same m h g3 (card_map _).symm ?_ ⟨q,mem_inter.mpr ⟨hq,?_⟩⟩
    · rw [cost,cost,← key,card_map]
    · rw [← eq]
      exact mem_map_of_mem _ hp
  refine ⟨u e,?_,by rw [← eq];exact (r p e).mpr t⟩
  have k := perm_cuts A f u r
  rw [← w] at k
  rw [← k]
  exact mem_map_of_mem _ he

theorem one_end (m : Mesh I) {e : E} (he : e ∈ cuts I A)
    {p q : P} (hp : p ∈ A) (hq : q ∈ A) (i : I p e) (j : I q e) : p = q := by
  obtain ⟨x,y,d,t,_,s⟩ := edge_cut I m e
  rcases (s A).mp he with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases (t p).mp i with rfl|rfl <;> rcases (t q).mp j with rfl|rfl <;>
    first | rfl | contradiction

/-- Each cut in a cubic vertex-transitive graph with at least g−2 vertices
  on either side costs at least g edges when g is a lower bound on girth. -/
theorem size (m : Mesh I) (h : AtLeast I g) (g3 : 3 ≤ g)
    (vt : Homogeneous I) (conn : Conn I) (q : Eligible g A) :
    g ≤ cost I A := by
  by_contra! less
  obtain ⟨B,b⟩ := atom_of_bad q less
  choose f hf step using b.every m h g3 vt conn
  let k := fun x : B => (⟨f x x.property,hf x x.property⟩ : ↥(cuts I B))
  have ki : Function.Injective k := by
    intro x y eq
    have d : f x x.property = f y y.property := congrArg Subtype.val eq
    apply Subtype.ext
    apply one_end m (hf x x.property) x.property y.property (step x x.property)
    rw [d]
    exact step _ _
  have le : B.card ≤ (cuts I B).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective k ki
  exact (not_le_of_gt b.few) ((b.large m h g3).1.trans le)


end
end Gillibert.Clique.Girth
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
/- A parity exchange on a square factor.  A perfect matching between
the squares can be joined to a choice of one pairing inside each square
so as to give connected support. -/
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {A : Type}

structure Swap (f : A → A) : Prop where
  inv : Function.Involutive f
  ne : ∀ x, f x ≠ x

def Locks (a b : A → A) (s : A → Bool) : Prop := ∀ x, s (a x) = s x ∧ s (b x) = s x
def choosePair (a b : A → A) (s : A → Bool) (x : A) := if s x then a x else b x

variable {a b c : A → A}

theorem swap_of_locks (ha : Swap a) (hb : Swap b) {s : A → Bool} (hs : Locks a b s) :
    Swap (choosePair a b s) := by
  constructor
  · intro x
    cases t : s x <;> simp [choosePair,t,(hs x).1,(hs x).2,hb.inv x,ha.inv x]
  · intro x
    unfold choosePair
    split
    · exact ha.ne x
    · exact hb.ne x

def square (a b : A → A) (x : A) : Finset A := {x,a x,b x,a (b x)}

theorem square_closed (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    (x z : A) : (a z ∈ square a b x ↔ z ∈ square a b x) ∧
                  (b z ∈ square a b x ↔ z ∈ square a b x) := by
  have h : ∀ w ∈ square a b x, a w ∈ square a b x ∧ b w ∈ square a b x := by
    intro w hw
    simp only [square,mem_insert,mem_singleton] at hw ⊢
    rcases hw with rfl|rfl|rfl|rfl <;>
      simp [ha.inv _,hb.inv _,← comm _]
  constructor
  · exact ⟨fun hz => ha.inv z ▸ (h _ hz).1,fun hz => (h _ hz).1⟩
  · exact ⟨fun hz => hb.inv z ▸ (h _ hz).2,fun hz => (h _ hz).2⟩

def toggle (a b : A → A) (s : A → Bool) (x z : A) : Bool :=
  if z ∈ square a b x then !(s z) else s z

theorem locks_toggle (ha : Swap a) (hb : Swap b) (comm : Function.Commute a b)
    {s : A → Bool} (hs : Locks a b s) (x : A) : Locks a b (toggle a b s x) := by
  intro z
  simp [toggle,(square_closed ha hb comm x z).1,(square_closed ha hb comm x z).2,
    (hs z).1,(hs z).2]

theorem square_distinct (ha : Swap a) (hb : Swap b) (diff : ∀ x, a x ≠ b x) (x : A) :
    x ≠ a x ∧ x ≠ b x ∧ x ≠ a (b x) ∧ a x ≠ b x ∧ a x ≠ a (b x) ∧ b x ≠ a (b x) := by
  refine ⟨(ha.ne _).symm,(hb.ne _).symm,?_,diff x,?_,(ha.ne _).symm⟩
  · intro h
    exact diff x ((congrArg a h).trans (ha.inv _))
  · exact fun h => hb.ne x (ha.inv.injective h).symm

variable [Fintype A]

theorem sum_swap (hc : Swap c) {g : A → Bit} (h : ∀ x, g (c x) = g x) :
    ∑ x, g x = 0 := by
  exact sum_ninvolution c (fun x => by rw [h]; exact bit_add _)
    (fun x _ => hc.ne x) (fun _ => mem_univ _) hc.inv

theorem square_sum (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    (g : A → Bit) (gc : ∀ z, g (c z) = g z)
    (gm : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z) :
    g x + (g (a x) + (g (b x) + g (a (b x)))) = 0 := by
  let Q := square a b x
  let g' := fun z => if z ∈ Q then 0 else g z
  have hpair : ∀ z, g' (choosePair a b s z) = g' z := by
    intro z
    have iff : choosePair a b s z ∈ Q ↔ z ∈ Q := by
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1
      · exact (square_closed ha hb comm x z).2
    by_cases hz : z ∈ Q
    · simp [g',hz,iff]
    · simp [g',hz,iff,gm z hz]
  have hsum : ∑ z ∈ Q, g z = 0 := by
    calc
      _ = ∑ z ∈ Q, (g z + g' z) := by
        apply Finset.sum_congr rfl
        intro z hz
        simp [g',hz]
      _ = ∑ z, (g z + g' z) := by
        apply Finset.sum_subset (subset_univ _)
        intro z _ hz
        simpa [g',hz] using bit_add (g z)
      _ = 0 := by rw [sum_add_distrib,sum_swap hc gc,sum_swap (swap_of_locks ha hb hs) hpair,zero_add]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := square_distinct ha hb diff x
  simpa [Q,square,h1,h2,h3,h4,h5,h6] using hsum

def Obs (c m : A → A) : Finset (A → Bit) :=
  univ.filter (fun f => (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z)

@[simp] theorem mem_obs {m : A → A} {f : A → Bit} :
    f ∈ Obs c m ↔ (∀ z, f (c z) = f z) ∧ ∀ z, f (m z) = f z := by
  simp [Obs]

theorem obs_decrease (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    {s : A → Bool} (hs : Locks a b s) (x : A)
    {f : A → Bit} (hf : f ∈ Obs c (choosePair a b s)) (ne : f (a x) ≠ f (b x)) :
    Obs c (choosePair a b (toggle a b s x)) ⊂ Obs c (choosePair a b s) := by
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  let t := toggle a b s x
  have tx : t x = !(s x) := by simp [t,toggle,square]
  constructor
  · intro g hg
    obtain ⟨gc,gm⟩ := mem_obs.mp hg
    have hout : ∀ z, z ∉ square a b x → g (choosePair a b s z) = g z := by
      intro z hz
      simpa [choosePair,toggle,hz] using gm z
    let w := fun z => if f z = f x then g z else 0
    have wc : ∀ z, w (c z) = w z := fun z => by simp [w,fc,gc]
    have wm : ∀ z, z ∉ square a b x → w (choosePair a b s z) = w z := by
      intro z hz
      simp [w,fm,hout z hz]
    have eq := square_sum ha hb hc comm diff hs x w wc wm
    have wx := fm x
    have wa := fm (a x)
    have wb := fm (b x)
    have gx := gm x
    have ga := gm (a x)
    have gb := gm (b x)
    have ht := locks_toggle ha hb comm hs x
    change g (choosePair a b t x) = _ at gx
    change g (choosePair a b t (a x)) = _ at ga
    change g (choosePair a b t (b x)) = _ at gb
    have ht' : Locks a b t := ht
    have all : g (a x) = g x ∧ g (b x) = g x ∧ g (a (b x)) = g x := by
      cases h : s x
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_false, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (a x) ≠ f x := wx ▸ ne
        simp only [w,wa,wx,hn,if_false,if_true,zero_add,add_zero] at eq
        have he : g (b x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨gx,he,gb.trans he⟩
      · simp only [choosePair,(hs x).1,(hs x).2,(ht' x).1,(ht' x).2,tx,h,
          Bool.not_true, Bool.false_eq_true,if_false,if_true,← comm x] at wx wa wb gx ga gb
        have hn : f (b x) ≠ f x := wx ▸ ne.symm
        simp only [w,wb,wx,hn,if_false,if_true,add_zero] at eq
        have he : g (a x) = g x := add_left_cancel (eq.trans (bit_add _).symm)
        exact ⟨he,gx,ga.trans he⟩
    have const : ∀ z ∈ square a b x, g z = g x := by
      intro z hz
      simp only [square,mem_insert,mem_singleton] at hz
      rcases hz with h|h|h|h <;> rw [h]
      · exact all.1
      · exact all.2.1
      · exact all.2.2
    refine mem_obs.mpr ⟨gc,?_⟩
    intro z
    by_cases hz : z ∈ square a b x
    · apply Eq.trans _ (const z hz).symm
      apply const
      unfold choosePair
      split
      · exact (square_closed ha hb comm x z).1.mpr hz
      · exact (square_closed ha hb comm x z).2.mpr hz
    · exact hout z hz
  · intro hin
    have ht := (mem_obs.mp (hin hf)).2 x
    change f (choosePair a b t x) = _ at ht
    have hx := fm x
    cases e : s x <;> simp [choosePair,tx,e] at ht hx <;> exact ne (by rw [ht,hx])

theorem square_linked (ha : Swap a) (hb : Swap b) (hc : Swap c)
    (comm : Function.Commute a b) (diff : ∀ x, a x ≠ b x)
    (joint : ∀ f : A → Bit, (∀ z, f (c z) = f z) → (∀ z, f (a z) = f z) →
      (∀ z, f (b z) = f z) → ∀ x y, f x = f y) :
    ∃ s : A → Bool, Locks a b s ∧ ∀ f ∈ Obs c (choosePair a b s), ∀ x y, f x = f y := by
  let T := {s : A → Bool // Locks a b s}
  have : Nonempty T := ⟨⟨fun _ => true,fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨s,hs⟩ := Finite.exists_min (fun s : T => (Obs c (choosePair a b s.val)).card)
  refine ⟨s.val,s.property,?_⟩
  intro f hf
  obtain ⟨fc,fm⟩ := mem_obs.mp hf
  have same : ∀ x, f (a x) = f (b x) := by
    intro x
    by_contra hn
    have lt := card_lt_card (obs_decrease ha hb hc comm diff s.property x hf hn)
    exact lt.not_ge (hs ⟨_,locks_toggle ha hb comm s.property x⟩)
  apply joint f fc
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z
  · intro z
    cases e : s.val z <;> simpa [choosePair,e,same z] using fm z

end
end Gillibert.Clique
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
namespace Gillibert.Clique
open scoped Classical
open Finset
noncomputable section

variable {E A : Type} [Fintype E] [Fintype A]

def Pairs (J : E → A → Prop) : Prop :=
  ∀ e x, J e x → ∃ y, y ≠ x ∧ ∀ z, J e z ↔ z = x ∨ z = y

def EvenAt (J : E → A → Prop) : Prop :=
  ∀ x, ∑ e, (if J e x then (1 : Bit) else 0) = 0

def LinksAll (J : E → A → Prop) : Prop :=
  ∀ f : A → Bit, (∀ e x y, J e x → J e y → f x = f y) → ∀ x y, f x = f y

lemma two_sum {I : Type} [Fintype I] (p : I → Prop) (x y : I) (h : y ≠ x)
    (hp : ∀ i, p i ↔ i = x ∨ i = y) (f : I → Bit) :
    ∑ i, (if p i then f i else 0) = f x + f y := by
  calc
    _ = ∑ i ∈ ({x,y} : Finset I), (if p i then f i else 0) := by
      symm
      apply Finset.sum_subset (subset_univ _)
      intro i _ hi
      have h' : ¬ p i := fun e => hi (by simpa using (hp i).mp e)
      exact if_neg h'
    _ = _ := by simp [hp,h.symm]

theorem path_of_even [Nonempty E] [DecidableEq E] (H J : E → A → Prop)
    (hn : ∀ e, ∃ x, H e x) (hj : ∀ e x, J e x → H e x)
    (pair : Pairs J) (even : EvenAt J) (linked : LinksAll J)
    (Γ : SimpleGraph E) (adj : ∀ a i j, H i a → H j a → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  have pick : ∀ e, ∃ x y, H e x ∧ H e y ∧
      (∀ f : A → Bit, (∑ z, if J e z then f z else 0) = f x + f y) ∧
      ∀ z, J e z → z = x ∨ z = y := by
    intro e
    by_cases h : ∃ z, J e z
    · obtain ⟨x,hx⟩ := h
      obtain ⟨y,hne,hxy⟩ := pair e x hx
      exact ⟨x,y,hj e x hx,hj e y ((hxy _).mpr (.inr rfl)),two_sum _ x y hne hxy,
        fun z => (hxy z).mp⟩
    · push Not at h
      obtain ⟨x,hx⟩ := hn e
      exact ⟨x,x,hx,hx,fun f => by simp [h,bit_add],fun z hz => (h z hz).elim⟩
  choose l r he using pick
  have hl : Linked l r := by
    intro f hf
    apply linked f
    intro e x y hx hy
    rcases (he e).2.2.2 x hx with rfl|rfl <;>
      rcases (he e).2.2.2 y hy with rfl|rfl <;> simp [hf]
  have hr : Balanced l r := by
    intro f
    calc
      _ = ∑ e, ∑ z, if J e z then f z else 0 := by
        exact Finset.sum_congr rfl fun e _ => ((he e).2.2.1 f).symm
      _ = 0 := by
        rw [sum_comm]
        apply Finset.sum_eq_zero
        intro z _
        simpa only [Finset.mul_sum,mul_ite,mul_zero,mul_one] using congrArg (f z * ·) (even z)
  have hit : ∀ e a, Touch l r e a → H e a := by
    intro e a ha
    rcases ha with rfl|rfl
    · exact (he e).1
    · exact (he e).2.1
  obtain ⟨x,s,hs,nd,cover⟩ := euler hl hr
  exact path_of_order s (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (hs.chain (fun a i j hi hj => adj a i j (hit i a hi) (hit j a hj)) nd) nd cover

end
end Gillibert.Clique
end

section
namespace Gillibert.Clique
open OMA.S_gillibert_ggraph_lovasz
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

theorem point_step (s : S) (x : G) : point s x = point s (s * x) := by
  rw [pt_eq,mul_inv_cancel_right]
  exact Subgroup.mem_zpowers _

theorem point_pair [Finite G] (s : S) (hs : orderOf (s : G) = 2)
    (x z : G) (hz : point s x = point s z) : z = x ∨ z = s * x := by
  have hh := (pt_eq s x z).mp hz
  obtain ⟨i,hi⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr hh)
  rw [← pow_mod_orderOf,hs] at hi
  have aux : i % 2 = 0 ∨ i % 2 = 1 := by omega
  have he := (congrArg (· * x) hi).symm
  rw [inv_mul_cancel_right] at he
  rcases aux with h|h
  · exact Or.inl (by simpa [h] using he)
  · exact Or.inr (by simpa [h] using he)

def byTag (s : S) (x : G) := (s : G) * x

theorem swap_tag (s : S) (hs : orderOf (s : G) = 2) : Swap (byTag s) := by
  constructor
  · intro x
    have hh := pow_orderOf_eq_one (s : G)
    rw [hs,pow_two] at hh
    simp [byTag,← mul_assoc,hh]
  · intro x he
    have h : (s : G) = 1 := mul_right_cancel (he.trans (one_mul x).symm)
    have h' := orderOf_eq_one_iff.mpr h
    omega

variable [Finite G]

theorem tags_observe (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2)
    (same : ∀ x, a (byTag (a x) x) = a x)
    (x : G) :
    ∃ y, y ≠ x ∧ ∀ z, (point (a x) x = point (a z) z ∨ point (a x) x = point (b z) z) ↔
      z = x ∨ z = y := by
  refine ⟨byTag (a x) x,(swap_tag _ (ha x)).ne x,?_⟩
  intro z
  constructor
  · rintro (h|h)
    · have he : a x = a z := congrArg Sigma.fst h
      rw [← he] at h
      exact point_pair _ (ha x) x z h
    · have he : a x = b z := congrArg Sigma.fst h
      rw [← he] at h
      rcases point_pair _ (ha x) x z h with rfl|rfl
      · exact (ne _ he.symm).elim
      · exact (ne _ (he.symm.trans (same x).symm)).elim
  · rintro (rfl|rfl)
    · exact .inl rfl
    · left
      rw [same]
      exact point_step _ _

/-- Two pointwise distinct labels per point yield a tour if both choices
give involutions on points and their joint orbit is all of G. -/
theorem path_of_pairings (a b : G → S) (ne : ∀ x, b x ≠ a x)
    (ha : ∀ x, orderOf (a x : G) = 2) (hb : ∀ x, orderOf (b x : G) = 2)
    (sa : ∀ x, a (byTag (a x) x) = a x) (sb : ∀ x, b (byTag (b x) x) = b x)
    (joint : ∀ f : G → Bit, (∀ x, f (byTag (a x) x) = f x) →
      (∀ x, f (byTag (b x) x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have := finite_vertex (S := S)
  let _ := Fintype.ofFinite (Vertex G S)
  have : Nonempty (Vertex G S) := ⟨point (a 1) 1⟩
  let J := fun v x => v = point (a x) x ∨ v = point (b x) x
  refine path_of_even hit J pt_covers ?_ ?_ ?_ ?_ _ hit_adj
  · intro v x hv
    rcases hv with rfl|rfl <;> exact rfl
  · intro e x he
    rcases he with rfl|rfl
    · exact tags_observe a b ne ha sa x
    · obtain ⟨y,hne,h⟩ := tags_observe b a (fun z => (ne z).symm) hb sb x
      exact ⟨y,hne,fun z => or_comm.trans (h z)⟩
  · intro x
    have hne : point (b x) x ≠ point (a x) x := fun h => ne x (congrArg Sigma.fst h)
    exact (two_sum (fun e => J e x) _ _ hne (fun _ => Iff.rfl) (fun _ => 1)).trans
      (bit_add _)
  · intro f hf
    apply joint f
    · intro x
      apply hf (point (a x) x) _ x _ (.inl rfl)
      exact .inl (by rw [sa]; exact point_step _ _)
    · intro x
      apply hf (point (b x) x) _ x _ (.inr rfl)
      exact .inr (by rw [sb]; exact point_step _ _)

theorem path_of_square_system (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : orderOf (a : G) = 2) (hb : orderOf (b : G) = 2) (hc : orderOf (c : G) = 2)
    (comm : Commute (a : G) (b : G))
    (joint : ∀ f : G → Bit, (∀ x, f (byTag c x) = f x) →
       (∀ x, f (byTag a x) = f x) → (∀ x, f (byTag b x) = f x) → ∀ x y, f x = f y) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite G
  have com : Function.Commute (byTag a) (byTag b) := by
    intro x
    simp only [byTag,← mul_assoc,comm.eq]
  have diff : ∀ x, byTag a x ≠ byTag b x := fun _ h => ab (Subtype.ext (mul_right_cancel h))
  obtain ⟨s,hs,obs⟩ := square_linked (swap_tag a ha) (swap_tag b hb) (swap_tag c hc)
    com diff joint
  let m := fun x => if s x then a else b
  refine path_of_pairings (fun _ => c) m ?_ (fun _ => hc) ?_ (fun _ => rfl) ?_ ?_
  · intro x
    unfold m
    split <;> assumption
  · intro x
    unfold m
    split <;> assumption
  · intro x
    cases t : s x <;> simp [m,t,(hs x).1,(hs x).2]
  · intro f fc fm
    apply obs f
    refine mem_obs.mpr ⟨fc,?_⟩
    intro x
    cases t : s x <;> simpa [choosePair,m,t] using fm x

omit [Finite G] in
theorem coloring_constant (hs : S.Nonempty) (hc : (gGraph G S).Connected)
    (f : G → Bit) (keep : ∀ s : S, ∀ x, f (byTag s x) = f x) :
    ∀ x y, f x = f y := by
  let K : Subgroup G :=
    { carrier := {g | ∀ x, f (g*x) = f x}
      one_mem' := fun x => by rw [one_mul]
      mul_mem' := by
        intro a b ha hb x
        rw [mul_assoc,ha _,hb _]
      inv_mem' := by
        intro a ha x
        simpa using (ha (a⁻¹*x)).symm }
  have eq := generated_by hs hc K (fun a ha => keep ⟨a,ha⟩)
  intro x y
  have h : x*y⁻¹ ∈ K := eq.ge (Subgroup.mem_top _)
  simpa using h y

/-- Three distinct involutions with a commuting pair. -/
theorem square_tags (a b c : S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (all : ∀ s : S, s = a ∨ s = b ∨ s = c)
    (orders : ∀ s : S, orderOf (s : G) = 2)
    (comm : Commute (a : G) (b : G)) (hc : (gGraph G S).Connected) :
    ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian := by
  apply path_of_square_system a b c ab ac bc (orders a) (orders b) (orders c) comm
  intro f fc fa fb
  apply coloring_constant (S := S) ⟨(a : G),a.property⟩ hc f
  intro s
  rcases all s with h|h|h <;> rw [h] <;> assumption


end
end Gillibert.Clique
end

section
open scoped Classical
namespace Gillibert.Clique.Girth
open Finset Module
noncomputable section

open OMA.S_gillibert_ggraph_lovasz
variable {G : Type} [Group G] {S : Set G}

def incident (x : G) (v : Vertex G S) := hit v x

variable [Fintype G] [Fintype (Vertex G S)]

theorem tagMesh (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 2) :
    Mesh (incident (S:=S)) := by
  constructor
  · intro v
    obtain ⟨x,hx⟩ := pt_covers v
    let s := v.1
    have d : x ≠ byTag s x := Ne.symm ((swap_tag s (ord s)).ne x)
    refine card_eq_two.mpr ⟨x,byTag s x,d,?_⟩
    ext y
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · intro hy
      exact point_pair s (ord s) x y (hx.trans (Eq.symm hy))
    rintro (rfl|rfl)
    · exact hx
    · exact (point_step s x).symm.trans hx
  intro x
  let _ := Fintype.ofFinite S
  have eq : univ.filter (incident x (S:=S)) = univ.image (fun s : S => point s x) := by
    ext v
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · exact fun h => ⟨v.1,h⟩
    rintro ⟨s,rfl⟩
    exact rfl
  have inj : Function.Injective (fun s : S => point s x) := fun _ _ e => congrArg Sigma.fst e
  rw [eq,card_image_of_injective _ inj,card_univ,← Nat.card_eq_fintype_card,three]

omit [Fintype G] in
theorem tagHomogeneous : Homogeneous (incident (S:=S)) := by
  intro p q
  let g := p⁻¹*q
  let f := Equiv.mulRight g
  let s := Equiv.ofBijective (translate g : Vertex G S → Vertex G S)
    (Finite.injective_iff_bijective.mp (translate_injective g))
  refine ⟨f,s,by change p*(p⁻¹*q) = _;simp,?_⟩
  intro x v
  constructor
  · intro e
    have t : point v.1 (x*g) = point v.1 ((pt_covers v).choose*g) := e
    have u := point_translate g⁻¹ t
    rw [mul_inv_cancel_right,mul_inv_cancel_right] at u
    exact u.trans (pt_covers v).choose_spec
  exact fun h => translate_hit g h

theorem tagConn (three : Nat.card S = 3) (hc : (gGraph G S).Connected) :
    Conn (incident (S:=S)) := by
  have hs : S.Nonempty := by
    by_contra! h
    simp [h] at three
  intro A ne full
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy⟩ := full
  by_contra! low
  have no (e : Vertex G S) : e ∉ cuts incident A := fun he =>
    (not_lt_of_ge low) (card_pos.mpr ⟨e,he⟩)
  let f := fun z => if z ∈ A then (1:Bit) else 0
  have all := coloring_constant hs hc f (by
    intro s z
    have a : incident z (point s z) := rfl
    have b : incident (byTag s z) (point s z) := (point_step s z).symm
    by_cases hz : z ∈ A <;> by_cases hw : byTag s z ∈ A
    · simp [f,hz,hw]
    · exact (no _ ((crossing _).mpr ⟨⟨z,hz,a⟩,⟨_,hw,b⟩⟩)).elim
    · exact (no _ ((crossing _).mpr ⟨⟨_,hw,b⟩,⟨z,hz,a⟩⟩)).elim
    · simp [f,hz,hw])
  have := all x y
  simp [f,hx,mem_compl.mp hy] at this

/-- Sharp restricted cut bound on the point set of three involution tags. -/
theorem tag_size (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 2)
    (hc : (gGraph G S).Connected) {g : ℕ} (g3 : 3 ≤ g) (h : AtLeast (incident (S:=S)) g)
    {A : Finset G} (left : g ≤ A.card + 2) (right : g ≤ Aᶜ.card + 2) :
    g ≤ cost (incident (S:=S)) A :=
  size (tagMesh three ord) h g3 tagHomogeneous (tagConn three hc) ⟨left,right⟩


end
end Gillibert.Clique.Girth
end

section
/-! Dominating trails as binary boundaries of edge sets. -/
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type}

lemma strip {l r : Option E → P} {x y : P} {s : List (Option E)}
    (h : Trace l r x y s) (ne : none ∉ s) :
    ∃ t : List E, s = t.map some ∧ Trace (l ∘ some) (r ∘ some) x y t := by
  induction h with
  | nil => exact ⟨[], rfl, .nil _⟩
  | @cons x y z u s hu h ih =>
    obtain ⟨t,rfl,ht⟩ := ih (fun a => ne (List.mem_cons_of_mem _ a))
    cases u with
    | none => exact (ne List.mem_cons_self).elim
    | some e => exact ⟨e::t, rfl, .cons hu ht⟩

lemma strip_loop {l r : Option E → P} {x y : P} {s : List (Option E)}
    (h : Trace l r x y s) (he : none ∈ s) (hn : s.Nodup) :
    ∃ a b : List E, ∃ p q, s = a.map some ++ none :: b.map some ∧
      Trace (l ∘ some) (r ∘ some) x p a ∧ Trace (l ∘ some) (r ∘ some) q y b := by
  induction h with
  | nil => simp at he
  | @cons x y z u s hu h ih =>
    obtain ⟨ht,hd⟩ := List.nodup_cons.mp hn
    cases u with
    | none =>
      obtain ⟨b,rfl,hb⟩ := strip h ht
      exact ⟨[],b,x,y,rfl,.nil _,hb⟩
    | some e =>
      obtain ⟨a,b,p,q,rfl,ha,hb⟩ := ih (by simpa using he) hd
      exact ⟨e::a,b,p,q,rfl,.cons hu ha,hb⟩

lemma trail [Fintype E] {l r : E → P} (h : Linked l r) (x y : P)
    (b : ∀ f : P → Bit, ∑ e, (f (l e) + f (r e)) = f x + f y) :
    ∃ p q t, Trace l r p q t ∧ t.Nodup ∧ ∀ e, e ∈ t := by
  let L : Option E → P := fun e => e.elim x l
  let R : Option E → P := fun e => e.elim y r
  have Link : Linked L R := fun f hf => h f fun e => hf (some e)
  have Bal : Balanced L R := by
    intro f
    rw [Fintype.sum_option]
    change (f x + f y) + ∑ e, (f (l e) + f (r e)) = 0
    rw [b,bit_add]
  obtain ⟨u,s,hs,nd,cover⟩ := euler Link Bal
  obtain ⟨a,c,p,q,rfl,ha,hc⟩ := strip_loop hs (cover none) nd
  refine ⟨q,p,c ++ a,hc.append ha,?_,?_⟩
  · have hperm : (a.map some ++ none :: c.map some).Perm ((none :: c.map some) ++ a.map some) := List.perm_append_comm
    have ht := (List.nodup_cons.mp (hperm.nodup_iff.mp nd)).2
    change (c.map some ++ a.map some).Nodup at ht
    rw [← List.map_append] at ht
    exact ht.of_map _
  intro e
  simpa [or_comm] using cover (some e)

variable [Fintype P]

def Connected (I : P → E → Prop) (B : Finset E) : Prop :=
  ∀ f : P → Bit, (∀ e ∈ B, ∀ p q, I p e → I q e → f p = f q) →
    ∀ x ∈ points I B, ∀ y ∈ points I B, f x = f y

def Dominates (I : P → E → Prop) (B : Finset E) : Prop :=
  ∀ e, ∃ p ∈ points I B, I p e

structure State (I : P → E → Prop) (B : Finset E) : Prop where
  link : Connected I B
  dom : Dominates I B

def odd (I : P → E → Prop) (B : Finset E) :=
  Finset.univ.filter fun p => Odd (part I B p).card

variable {I : P → E → Prop} {B : Finset E}

@[simp] lemma mem_odd {p : P} : p ∈ odd I B ↔ Odd (part I B p).card := by simp [odd]

@[simp] lemma mem_points {p : P} : p ∈ points I B ↔ 0 < (part I B p).card := by simp [points]

omit [Fintype P] in
@[simp] lemma mem_part {p : P} {e : E} : e ∈ part I B p ↔ e ∈ B ∧ I p e := mem_filter

lemma on_support {p : P} {e : E} (he : e ∈ B) (hp : I p e) : p ∈ points I B :=
  mem_points.mpr (card_pos.mpr ⟨e, mem_part.mpr ⟨he,hp⟩⟩)

lemma odd_support (I : P → E → Prop) (B : Finset E) : odd I B ⊆ points I B := by
  intro p hp
  rw [mem_points]
  obtain ⟨k,hk⟩ := mem_odd.mp hp
  omega

variable [Fintype E]

lemma tips_pair (m : Mesh I) (e : E) :
    ∃ x y, x ≠ y ∧ ∀ p, I p e ↔ p = x ∨ p = y := by
  obtain ⟨x,y,hne,h⟩ := card_eq_two.mp (show (tips I e).card = 2 from m.two e)
  exact ⟨x,y,hne,fun p => by rw [← mem_tips I p e, h]; simp⟩

lemma odd_balance (m : Mesh I) (B : Finset E) : Even (odd I B).card := by
  let d := fun p => (part I B p).card
  have h (p : P) : d p = (if Odd (d p) then 1 else 0) + 2 * (d p / 2) := by
    simp only [Nat.odd_iff]
    split <;> omega
  have eq : ∑ p, d p = (odd I B).card + 2 * ∑ p, d p / 2 := by
    simp only [odd, card_filter]
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => h p
  rw [show ∑ p, d p = B.card * 2 from balance I m B] at eq
  rw [Nat.even_iff]
  omega


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P] [Fintype E] {I : P → E → Prop} {B : Finset E}

lemma star_sum (m : Mesh I) (B : Finset E) (p : P) (a : Bit) :
    (∑ e ∈ B, if I p e then a else 0) = if p ∈ odd I B then a else 0 := by
  rw [← sum_filter,sum_const]
  change (part I B p).card • a = _
  simp only [mem_odd]
  have h := part_three I m B p
  interval_cases d : (part I B p).card <;>
    simp [Nat.odd_iff, show (3:Bit) = 1 by decide, two_mul, bit_add]

lemma total (m : Mesh I) (B : Finset E) (f : P → Bit) :
    ∑ e ∈ B, ∑ p, (if I p e then f p else 0) = ∑ p ∈ odd I B, f p := by
  rw [sum_comm]
  simp only [star_sum m,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma two_odd [Nonempty E] (m : Mesh I) (h : State I B) (small : (odd I B).card ≤ 2) :
    ∃ x ∈ points I B, ∃ y ∈ points I B, ∀ f : P → Bit,
       ∑ p ∈ odd I B, f p = f x + f y := by
  obtain ⟨k,hk⟩ := odd_balance m B
  by_cases z : (odd I B).card = 0
  · obtain ⟨x,hx,_⟩ := h.dom (Classical.arbitrary E)
    exact ⟨x,hx,x,hx,fun f => by rw [card_eq_zero.mp z,sum_empty,bit_add]⟩
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp (show (odd I B).card = 2 by omega)
  exact ⟨x,odd_support _ _ (by simp [eq]),y,odd_support _ _ (by simp [eq]),fun f => by
    simp [eq,ne]⟩

lemma representatives (m : Mesh I) (h : State I B) (e : E) :
    ∃ x y : ↥(points I B), I x.val e ∧ I y.val e ∧
      (e ∈ B → ∀ p, I p e ↔ p = x.val ∨ p = y.val) ∧
      ∀ f : P → Bit, f x.val + f y.val =
        if e ∈ B then ∑ p, (if I p e then f p else 0) else 0 := by
  by_cases he : e ∈ B
  · obtain ⟨x,y,ne,all⟩ := tips_pair m e
    have hx : I x e := (all _).mpr (.inl rfl)
    have hy : I y e := (all _).mpr (.inr rfl)
    refine ⟨⟨x,on_support he hx⟩,⟨y,on_support he hy⟩,hx,hy,fun _ => all,?_⟩
    intro f
    rw [if_pos he]
    exact (two_sum _ x y ne.symm all f).symm
  obtain ⟨x,hx,hxe⟩ := h.dom e
  exact ⟨⟨x,hx⟩,⟨x,hx⟩,hxe,hxe,fun h => (he h).elim,fun f => by simp [he,bit_add]⟩

/-- The subgraph with edges B is connected on its support, has at most two odd
vertices, and its support meets every label. -/
theorem path_of_few [Nonempty E] [DecidableEq E] (m : Mesh I)
    (h : State I B) (small : (odd I B).card ≤ 2)
    (Γ : SimpleGraph E) (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨x,hx,y,hy,ends⟩ := two_odd m h small
  choose l r reps using representatives m h
  let ext (f : ↥(points I B) → Bit) : P → Bit := fun p =>
    if hp : p ∈ points I B then f ⟨p,hp⟩ else 0
  have res (f : ↥(points I B) → Bit) (p : ↥(points I B)) : ext f p.val = f p := by
    simp only [ext,dif_pos p.property]
  have link : Linked l r := by
    intro f hf p q
    rw [← res f p,← res f q]
    apply h.link (ext f) _ _ p.property _ q.property
    intro e he a b ha hb
    rcases ((reps e).2.2.1 he _).mp ha with rfl|rfl <;>
      rcases ((reps e).2.2.1 he _).mp hb with rfl|rfl <;> simp only [res,hf]
  have bal : ∀ f : ↥(points I B) → Bit, ∑ e, (f (l e) + f (r e)) = f ⟨x,hx⟩ + f ⟨y,hy⟩ := by
    intro f
    rw [← res f ⟨x,hx⟩, ← res f ⟨y,hy⟩]
    refine Eq.trans ?_ ((total m B (ext f)).trans (ends (ext f)))
    rw [← univ_inter B,← filter_mem_eq_inter,sum_filter]
    apply sum_congr rfl
    intro e _
    rw [← res f (l e),← res f (r e)]
    by_cases he : e ∈ B <;> simpa [he] using (reps e).2.2.2 (ext f)
  obtain ⟨_,_,t,ht,nd,cover⟩ := trail link ⟨x,hx⟩ ⟨y,hy⟩ bal
  have inc (e : E) (p : ↥(points I B)) (a : Touch l r e p) : I p.val e := by
    rcases a with rfl|rfl
    · exact (reps e).1
    exact (reps e).2.1
  exact path_of_order t (List.ne_nil_of_mem (cover (Classical.arbitrary E)))
    (ht.chain (fun p i j h₁ h₂ => adj _ i j (inc _ p h₁) (inc _ p h₂)) nd) nd cover


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B : Finset E}

structure Optimum (I : P → E → Prop) (B : Finset E) : Prop extends State I B where
  few : ∀ A, State I A → (odd I B).card ≤ (odd I A).card
  large : ∀ A, State I A → (odd I A).card ≤ (odd I B).card →
    (points I A).card ≤ (points I B).card

lemma Optimum.transfer (h : Optimum I B) (a : State I A)
    (low : (odd I A).card ≤ (odd I B).card) (inc : points I B ⊆ points I A) :
    Optimum I A ∧ points I A = points I B ∧ (odd I A).card = (odd I B).card := by
  have eq := le_antisymm low (h.few A a)
  have sup := eq_of_subset_of_card_le inc (h.large A a low)
  refine ⟨⟨a,?_,?_⟩,sup.symm,eq⟩
  · intro C s
    exact low.trans (h.few C s)
  · intro C s le
    exact (h.large C s (le.trans low)).trans (card_le_card inc)

variable [Fintype E]

lemma full (m : Mesh I) (conn : Conn I) : State I univ := by
  constructor
  · intro f hf x _ y _
    by_contra ne
    let C := univ.filter (fun p => f p = f x)
    have h := conn C ⟨x,by simp [C]⟩ ⟨y,by simp [C,Ne.symm ne]⟩
    obtain ⟨e,he⟩ := card_pos.mp h
    obtain ⟨⟨a,ha,ia⟩,b,hb,ib⟩ := (crossing I).mp he
    exact hb (mem_filter.mpr ⟨mem_univ _,(hf e (mem_univ e) b a ib ia).trans (mem_filter.mp ha).2⟩)
  intro e
  obtain ⟨x,_,_,all⟩ := tips_pair m e
  have i : I x e := (all x).mpr (.inl rfl)
  exact ⟨x,on_support (mem_univ _) i,i⟩

lemma exists_optimum (m : Mesh I) (conn : Conn I) : ∃ B, Optimum I B := by
  let T := univ.filter (State I)
  have t (B : Finset E) : B ∈ T ↔ State I B := by simp [T]
  obtain ⟨A,hA,hmin⟩ := T.exists_min_image (fun B => (odd I B).card)
    ⟨univ,(t _).mpr (full m conn)⟩
  let U := T.filter (fun B => (odd I B).card ≤ (odd I A).card)
  obtain ⟨B,hB,hmax⟩ := U.exists_max_image (fun B => (points I B).card)
    ⟨A,mem_filter.mpr ⟨hA,le_rfl⟩⟩
  obtain ⟨inT,le⟩ := mem_filter.mp hB
  refine ⟨B,⟨(t B).mp inT,fun D s => le.trans (hmin D ((t _).mpr s)),?_⟩⟩
  intro D s low
  exact hmax D (mem_filter.mpr ⟨(t _).mpr s,low.trans le⟩)

lemma obstruction [Nonempty E] [DecidableEq E] (m : Mesh I) (conn : Conn I)
    (Γ : SimpleGraph E) (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j)
    (no : ¬∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ B, Optimum I B ∧ 4 ≤ (odd I B).card := by
  obtain ⟨B,h⟩ := exists_optimum m conn
  refine ⟨B,h,?_⟩
  have large : ¬ (odd I B).card ≤ 2 := fun low => no (path_of_few m h.toState low Γ adj)
  obtain ⟨n,hn⟩ := odd_balance m B
  omega

variable {G : Type} [Group G] [Fintype G] {S : Set G} [Fintype (Vertex G S)]

lemma tag_obstruction (hc : (gGraph G S).Connected)
    (three : Nat.card S = 3) (ord : ∀ s : S, orderOf (s : G) = 2)
    (no : ¬ ∃ (u v : Vertex G S) (p : (gGraph G S).Walk u v), p.IsHamiltonian) :
    ∃ B, Optimum (incident (S:=S)) B ∧ 4 ≤ (odd incident B).card := by
  let _ : Nonempty (Vertex G S) := hc.nonempty
  exact obstruction (tagMesh three ord) (tagConn three hc) _ hit_adj no


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} {I : P → E → Prop} {A B : Finset E}

def degree (I : P → E → Prop) (B : Finset E) (p : P) := (part I B p).card

structure Edge (I : P → E → Prop) (e : E) (x y : P) : Prop where
  left : I x e
  right : I y e
  ne : x ≠ y

variable {e : E} {x y : P}
lemma Edge.symm (h : Edge I e x y) : Edge I e y x := ⟨h.right,h.left,h.ne.symm⟩

lemma degree_add (ne : e ∉ B) (p : P) :
    degree I (insert e B) p = degree I B p + if I p e then 1 else 0 := by
  simp only [degree,part,card_filter,sum_insert ne]
  exact add_comm _ _

lemma degree_erase (he : e ∈ B) (p : P) :
    degree I B p = degree I (B.erase e) p + if I p e then 1 else 0 := by
  have t := degree_add (I:=I) (notMem_erase e B) p
  rwa [insert_erase he] at t

variable [Fintype P]
lemma points_mono (I : P → E → Prop) (ab : A ⊆ B) : points I A ⊆ points I B := by
  intro p hp
  obtain ⟨e,he⟩ := card_pos.mp (mem_points.mp hp)
  exact on_support (ab (mem_part.mp he).1) (mem_part.mp he).2

lemma moved (h : Optimum I B) (s : State I A) (inc : points I B ⊆ points I A)
    (hx : x ∈ odd I B) (nx : x ∉ odd I A)
    (same : ∀ p : P, p ≠ x → p ≠ y → degree I A p = degree I B p) :
    Optimum I A ∧ points I A = points I B ∧ y ∈ odd I A ∧ y ∉ odd I B := by
  let R := (odd I B).erase x
  have lt : R.card < (odd I B).card := card_erase_lt_of_mem hx
  have sub : odd I A ⊆ insert y R := by
    intro p hp
    by_cases py : p = y
    · exact mem_insert.mpr (.inl py)
    have px : p ≠ x := fun q => nx (q ▸ hp)
    refine mem_insert.mpr (.inr (mem_erase.mpr ⟨px,?_⟩))
    rw [mem_odd]
    change Odd (degree I B p)
    rw [← same _ px py]
    exact mem_odd.mp hp
  have low := card_le_card sub
  have up : (insert y R).card ≤ R.card + 1 := card_insert_le _ _
  have samesize := h.few A s
  have eq := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨good,supp,_⟩ := h.transfer s (by omega) inc
  have ya : y ∈ odd I A := eq.symm ▸ mem_insert_self _ _
  refine ⟨good,supp,ya,?_⟩
  intro hy
  have yx : y ≠ x := fun q => nx (q ▸ ya)
  have hyR : y ∈ R := mem_erase.mpr ⟨yx,hy⟩
  rw [insert_eq_of_mem hyR] at low
  omega

variable [Fintype E]

lemma Edge.ends (h : Edge I e x y) (m : Mesh I) {p : P} (a : I p e) : p = x ∨ p = y := by
  obtain ⟨u,v,ne,all⟩ := tips_pair m e
  have hx := (all x).mp h.left
  have hy := (all y).mp h.right
  have hp := (all p).mp a
  have := h.ne
  grind

lemma other (m : Mesh I) (h : I x e) : ∃ y, Edge I e x y := by
  obtain ⟨u,v,ne,all⟩ := tips_pair m e
  rcases (all x).mp h with rfl|rfl
  · exact ⟨v,h,(all v).mpr (.inr rfl),ne⟩
  exact ⟨u,h,(all u).mpr (.inl rfl),ne.symm⟩

omit [Fintype E] in
lemma Connected.grow (h : Connected I B) (hx : x ∈ points I B) (a : I x e) :
    Connected I (insert e B) := by
  intro f hf p hp q hq
  have same (u : P) (hu : u ∈ points I (insert e B)) : f u = f x := by
    obtain ⟨v,hv⟩ := card_pos.mp (mem_points.mp hu)
    obtain ⟨av,iu⟩ := mem_part.mp hv
    rcases mem_insert.mp av with rfl|hb
    · exact hf v (mem_insert_self _ _) _ _ iu a
    exact h f (fun w hw => hf w (mem_insert_of_mem hw)) _ (on_support hb iu) _ hx
  exact (same p hp).trans (same q hq).symm

omit [Fintype E] in
lemma State.grow (h : State I B) (hx : x ∈ points I B) (a : I x e) :
    State I (insert e B) := by
  refine ⟨h.link.grow hx a,?_⟩
  intro d
  obtain ⟨p,hp,i⟩ := h.dom d
  exact ⟨p,points_mono I (subset_insert _ _) hp,i⟩

lemma Optimum.add (h : Optimum I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (ne : e ∉ B) :
    Optimum I (insert e B) ∧ points I (insert e B) = points I B ∧
    degree I B x = 1 ∧ degree I B y = 2 := by
  have s := h.toState.grow (odd_support I B hx) a.left
  have dx := degree_add (I:=I) ne x
  have dy := degree_add (I:=I) ne y
  rw [if_pos a.left] at dx
  rw [if_pos a.right] at dy
  have oddx : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hx)
  have nx : x ∉ odd I (insert e B) := by
    rw [mem_odd,Nat.odd_iff]
    change degree I (insert e B) x % 2 ≠ 1
    omega
  have same (p : P) (px : p ≠ x) (py : p ≠ y) : degree I (insert e B) p = degree I B p := by
    rw [degree_add ne,if_neg (fun i => (a.ends m i).elim px py),add_zero]
  obtain ⟨good,supp,_,ny⟩ := moved h s (points_mono _ (subset_insert _ _)) hx nx same
  have dmx : degree I (insert e B) x ≤ 3 := part_three I m _ _
  have dmy : degree I (insert e B) y ≤ 3 := part_three I m _ _
  have pos : 0 < degree I B y := mem_points.mp (supp ▸
    on_support (B:=insert e B) (mem_insert_self _ _) a.right)
  have eveny : degree I B y % 2 ≠ 1 := fun r => ny (mem_odd.mpr (Nat.odd_iff.mpr r))
  exact ⟨good,supp,by omega,by omega⟩


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} {I : P → E → Prop} {B : Finset E}
variable {e : E} {x y : P}

def ConstantOn (I : P → E → Prop) (B : Finset E) (f : P → Bit) : Prop :=
  ∀ d ∈ B, ∀ u v, I u d → I v d → f u = f v

def OnCycle (I : P → E → Prop) (B : Finset E) (e : E) : Prop :=
  ∀ f : P → Bit, ConstantOn I (B.erase e) f → ∀ u v, I u e → I v e → f u = f v

lemma OnCycle.across (h : OnCycle I B e) (f : P → Bit) (a : ConstantOn I (B.erase e) f) :
    ConstantOn I B f := by
  intro d hd
  by_cases same : d = e
  · subst d
    exact h f a
  exact a d (mem_erase.mpr ⟨same,hd⟩)

lemma OnCycle.positive (h : OnCycle I B e) (a : Edge I e x y) :
    0 < degree I (B.erase e) x := by
  by_contra! no
  let f : P → Bit := fun p => if p = x then 1 else 0
  have g : ConstantOn I (B.erase e) f := by
    intro d hd u v iu iv
    have ne (w : P) (iw : I w d) : w ≠ x := by
      intro q
      subst w
      exact (not_lt.mpr no) (card_pos.mpr ⟨d,mem_part.mpr ⟨hd,iw⟩⟩)
    simp [f,ne u iu,ne v iv]
  have z := h f g x y a.left a.right
  simp [f,a.ne.symm] at z

variable [Fintype P]
lemma erase_points (d : degree I B x ≥ 2) (he : e ∈ B) : x ∈ points I (B.erase e) := by
  have eq := degree_erase (I:=I) he x
  rw [mem_points]
  change 0 < degree I (B.erase e) x
  split at eq <;> omega

lemma keep_points (h : x ∈ points I B) (no : ¬ I x e) : x ∈ points I (B.erase e) := by
  obtain ⟨d,hd⟩ := card_pos.mp (mem_points.mp h)
  obtain ⟨hb,i⟩ := mem_part.mp hd
  exact on_support (mem_erase.mpr ⟨fun a => no (a ▸ i),hb⟩) i

variable [Fintype E]
lemma OnCycle.support (h : OnCycle I B e) (m : Mesh I) :
    points I B ⊆ points I (B.erase e) := by
  intro p hp
  by_cases i : I p e
  · obtain ⟨q,a⟩ := other m i
    exact mem_points.mpr (h.positive a)
  exact keep_points hp i

lemma State.erase (h : State I B) (m : Mesh I) (safe : OnCycle I B e) :
    State I (B.erase e) := by
  constructor
  · have sub := points_mono I (erase_subset e B)
    exact fun f hf p hp q hq => h.link f (safe.across f hf) _ (sub hp) _ (sub hq)
  intro d
  obtain ⟨p,hp,i⟩ := h.dom d
  exact ⟨p,safe.support m hp,i⟩

lemma Optimum.erase (h : Optimum I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e) :
    Optimum I (B.erase e) ∧ points I (B.erase e) = points I B ∧
    degree I B x = 3 ∧ degree I B y = 2 := by
  have s := h.toState.erase m safe
  have dx := degree_erase (I:=I) he x
  have dy := degree_erase (I:=I) he y
  rw [if_pos a.left] at dx
  rw [if_pos a.right] at dy
  have oddx : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hx)
  have nx : x ∉ odd I (B.erase e) := by
    rw [mem_odd,Nat.odd_iff]
    change degree I (B.erase e) x % 2 ≠ 1
    omega
  have same (p : P) (px : p ≠ x) (py : p ≠ y) : degree I (B.erase e) p = degree I B p := by
    rw [degree_erase he,if_neg (fun i => (a.ends m i).elim px py),add_zero]
  obtain ⟨good,supp,_,ny⟩ := moved h s (safe.support m) hx nx same
  have dmx : degree I B x ≤ 3 := part_three I m _ _
  have dmy : degree I B y ≤ 3 := part_three I m _ _
  have px := safe.positive a
  have py := safe.positive a.symm
  have eveny : degree I B y % 2 ≠ 1 := fun r => ny (mem_odd.mpr (Nat.odd_iff.mpr r))
  exact ⟨good,supp,by omega,by omega⟩

/-- Adding an inactive edge at a leaf puts this edge on a cycle. -/
lemma Optimum.close (h : Optimum I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (ne : e ∉ B) : OnCycle I (insert e B) e := by
  have supp := (h.add m hx a ne).2.1
  intro f hf p q ip iq
  rw [erase_insert ne] at hf
  rw [← h.link f hf p (by rw [← supp];exact on_support (mem_insert_self _ _) ip)
    q (by rw [← supp];exact on_support (mem_insert_self _ _) iq)]



end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} {I : P → E → Prop} {B : Finset E}
variable {e : E} {x y : P}

lemma empty_at_leaf (d : degree I B x = 1) (he : e ∈ B) (a : I x e) :
    degree I (B.erase e) x = 0 := by
  have t := degree_erase (I:=I) he x
  rw [if_pos a] at t
  omega

lemma no_leaf (d : degree I B x = 1) (he : e ∈ B) (a : I x e)
    {g : E} (hg : g ∈ B.erase e) : ¬ I x g := by
  intro i
  have l : 0 < degree I (B.erase e) x := card_pos.mpr ⟨g,mem_part.mpr ⟨hg,i⟩⟩
  rw [empty_at_leaf d he a] at l
  exact lt_irrefl _ l

variable [Fintype P]
lemma odd_one (d : degree I B x = 1) : x ∈ odd I B := by
  rw [mem_odd]
  change Odd (degree I B x)
  simp [d]

lemma odd_three (d : degree I B x = 3) : x ∈ odd I B := by
  rw [mem_odd]
  change Odd (degree I B x)
  simp [d,Nat.odd_iff]

variable [Fintype E]
lemma Optimum.leaf_covers (h : Optimum I B) (m : Mesh I) (d : degree I B x = 1)
    (a : Edge I e x y) : y ∈ points I B := by
  by_cases hb : e ∈ B
  · exact on_support hb a.right
  have t := (h.add m (odd_one d) a hb).2.2.2
  rw [mem_points]
  change 0 < degree I B y
  omega

lemma Optimum.prune (h : Optimum I B) (m : Mesh I) (d : degree I B x = 1)
    (a : Edge I e x y) (he : e ∈ B) (dy : 2 ≤ degree I B y) :
    State I (B.erase e) := by
  have away (p : P) (hp : p ∈ points I B) (np : p ≠ x) : p ∈ points I (B.erase e) := by
    by_cases pe : I p e
    · have py := (a.ends m pe).resolve_left np
      exact py ▸ erase_points dy he
    exact keep_points hp pe
  constructor
  · intro f hf p hp q hq
    let g : P → Bit := fun u => if u = x then f y else f u
    have act (u : P) (hu : u ∈ points I (B.erase e)) : g u = f u := by
      have ne : u ≠ x := by
        intro ue
        subst u
        have lt : 0 < degree I (B.erase e) x := mem_points.mp hu
        rw [empty_at_leaf d he a.left] at lt
        omega
      exact if_neg ne
    have link : ConstantOn I B g := by
      intro v hv u w ui wi
      by_cases ve : v = e
      · subst v
        rcases a.ends m ui with rfl|rfl <;> rcases a.ends m wi with rfl|rfl <;> simp [g]
      have hv' : v ∈ B.erase e := mem_erase.mpr ⟨ve,hv⟩
      rw [act u (on_support hv' ui),act w (on_support hv' wi)]
      exact hf _ hv' _ _ ui wi
    rw [← act p hp, ← act q hq]
    exact h.link g link _ (points_mono I (erase_subset _ _) hp) _
      (points_mono I (erase_subset _ _) hq)
  intro v
  obtain ⟨p,hp,i⟩ := h.dom v
  by_cases epx : p = x
  · subst p
    obtain ⟨z,t⟩ := other m i
    exact ⟨z,away _ (h.leaf_covers m d t) t.ne.symm,t.right⟩
  exact ⟨p,away _ hp epx,i⟩

lemma Optimum.leaf_near (h : Optimum I B) (m : Mesh I) (d : degree I B x = 1)
    (a : Edge I e x y) (he : e ∈ B) : degree I B y ≠ 3 := by
  intro dy
  have q := h.prune m d a he (by omega)
  have nx : x ∉ odd I (B.erase e) := by
    rw [mem_odd]
    change ¬ Odd (degree I (B.erase e) x)
    simp [empty_at_leaf d he a.left]
  have ny : y ∉ odd I (B.erase e) := by
    have l := degree_erase (I:=I) he y
    rw [if_pos a.right] at l
    rw [mem_odd]
    change ¬ Odd (degree I (B.erase e) y)
    simp [show degree I (B.erase e) y = 2 by omega]
  have sub : odd I (B.erase e) ⊆ (odd I B).erase x := by
    intro p hp
    have ne : p ≠ x := fun t => nx (t ▸ hp)
    have no : ¬ I p e := fun i => ny ((a.ends m i).resolve_left ne ▸ hp)
    refine mem_erase.mpr ⟨ne,mem_odd.mpr ?_⟩
    change Odd (degree I B p)
    rw [degree_erase he,if_neg no,add_zero]
    exact mem_odd.mp hp
  exact not_lt_of_ge (h.few _ q) ((card_le_card sub).trans_lt (card_erase_lt_of_mem (odd_one d)))

lemma Optimum.vacancy (h : Optimum I B) (m : Mesh I) (d : degree I B x = 3)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e)
    {v : E} {z : P} (t : Edge I v y z) (ne : v ∉ B) :
    degree I B z = 2 := by
  obtain ⟨q,_,_,dy⟩ := h.erase m (odd_three d) a he safe
  have l := degree_erase (I:=I) he y
  rw [if_pos a.right] at l
  have dy' := odd_one (show degree I (B.erase e) y = 1 by omega)
  have zz := (q.add m dy' t (fun h => ne (mem_of_mem_erase h))).2.2.2
  have no : ¬ I z e := by
    intro i
    have eq := (a.ends m i).resolve_right t.ne.symm
    subst z
    have cap : degree I (insert v B) x ≤ 3 := part_three I m _ _
    rw [degree_add ne,if_pos t.right] at cap
    omega
  rw [degree_erase he,if_neg no,add_zero,zz]



end
end Gillibert.Line
end

section
namespace Gillibert.Line
open Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B : Finset E}
variable {e : E} {x y : P}

structure Saturated (I : P → E → Prop) (B : Finset E) : Prop extends Optimum I B where
  noLeaf : ∀ p, degree I B p ≠ 1

variable [Fintype E]
lemma full_or_gap (m : Mesh I) (x : P) (B : Finset E) :
    degree I B x = 3 ∨ ∃ e ∉ B, I x e := by
  by_cases h : ∀ e, I x e → e ∈ B
  · have eq : part I B x = row I x := by
      ext e
      rw [mem_part,mem_row]
      exact ⟨And.right,fun a => ⟨h e a,a⟩⟩
    exact .inl ((congrArg Finset.card eq).trans (m.three x))
  push Not at h
  obtain ⟨e,i,ne⟩ := h
  exact .inr ⟨e,ne,i⟩

lemma Optimum.saturate (h : Optimum I B) (m : Mesh I) :
    ∃ C, Saturated I C ∧ points I C = points I B ∧ (odd I C).card = (odd I B).card := by
  let T := univ.filter (fun C => Optimum I C ∧ points I C = points I B)
  obtain ⟨C,hC,hmax⟩ := T.exists_max_image card ⟨B,mem_filter.mpr ⟨mem_univ _,h,rfl⟩⟩
  obtain ⟨opt,supp⟩ := (mem_filter.mp hC).2
  have eq := le_antisymm (opt.few _ h.toState) (h.few _ opt.toState)
  refine ⟨C,⟨opt,?_⟩,supp,eq⟩
  intro p d
  obtain ⟨a,ne,i⟩ := (full_or_gap m p C).resolve_left (by omega)
  obtain ⟨q,t⟩ := other m i
  obtain ⟨z,s,_,_⟩ := opt.add m (odd_one d) t ne
  have le := hmax (insert a C) (mem_filter.mpr ⟨mem_univ _,z,s.trans supp⟩)
  rw [card_insert_of_notMem ne] at le
  omega

lemma Saturated.high (h : Saturated I B) (m : Mesh I) (hx : x ∈ odd I B) :
    degree I B x = 3 := by
  have oddx : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hx)
  have he := h.noLeaf x
  have cap : degree I B x ≤ 3 := part_three I m _ _
  omega

lemma saturated_obstruction [Nonempty E] [DecidableEq E] (m : Mesh I) (conn : Conn I)
    (Γ : SimpleGraph E) (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j)
    (no : ¬∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian) :
    ∃ B, Saturated I B ∧ 4 ≤ (odd I B).card := by
  obtain ⟨B,h,large⟩ := obstruction m conn Γ adj no
  obtain ⟨C,q,_,eq⟩ := h.saturate m
  exact ⟨C,q,eq.symm ▸ large⟩

/-- Two consecutive edges of a cycle from a trivalent vertex cannot
end at another trivalent vertex. -/
lemma Optimum.two_steps (h : Optimum I B) (m : Mesh I) (hx : degree I B x = 3)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e)
    {z : P} {d : E} (b : Edge I d y z) (hd : d ∈ B) (ne : d ≠ e)
    (diff : z ≠ x) : degree I B z ≠ 3 := by
  obtain ⟨opt,_,_,dy⟩ := h.erase m (odd_three hx) a he safe
  have deg := degree_erase (I:=I) he y
  rw [if_pos a.right] at deg
  have yleaf : degree I (B.erase e) y = 1 := by omega
  have ok := opt.leaf_near m yleaf b (mem_erase.mpr ⟨ne,hd⟩)
  have no : ¬ I z e := fun i => (a.ends m i).elim diff b.ne.symm
  rw [degree_erase he,if_neg no,add_zero]
  exact ok

lemma Saturated.shift (h : Saturated I B) (m : Mesh I) (hx : x ∈ odd I B)
    (a : Edge I e x y) (he : e ∈ B) (safe : OnCycle I B e)
    {v : E} {z : P} (t : Edge I v y z) (ne : v ∉ B) :
    Saturated I (insert v (B.erase e)) ∧ points I (insert v (B.erase e)) = points I B ∧
    degree I (insert v (B.erase e)) z = 3 ∧ OnCycle I (insert v (B.erase e)) v := by
  obtain ⟨q,supp,dx,dy⟩ := h.erase m hx a he safe
  have deg := degree_erase (I:=I) he y
  rw [if_pos a.right] at deg
  have yleaf := odd_one (show degree I (B.erase e) y = 1 by omega)
  have nv : v ∉ B.erase e := fun h' => ne (mem_of_mem_erase h')
  obtain ⟨r,s,_,dz⟩ := q.add m yleaf t nv
  refine ⟨⟨r,?_⟩,s.trans supp,?_,q.close m yleaf t nv⟩
  · intro p
    have old := h.noLeaf p
    have da := degree_add (I:=I) nv p
    have de := degree_erase (I:=I) he p
    by_cases pe : I p e
    · rcases a.ends m pe with rfl|rfl
      · rw [if_pos pe] at de
        split at da <;> omega
      rw [if_pos pe] at de
      rw [if_pos t.left] at da
      omega
    rw [if_neg pe] at de
    by_cases pv : I p v
    · rcases t.ends m pv with rfl|rfl
      · exact (pe a.right).elim
      rw [if_pos pv] at da
      omega
    rw [if_neg pv] at da
    omega
  rw [degree_add nv,if_pos t.right,dz]




end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G}

structure Long (S : Set G) : Prop where
  three : Nat.card S = 3
  ord : ∀ s : S, orderOf (s : G) = 2
  gen : Subgroup.closure S = ⊤
  pair : ∀ a b : S, a ≠ b → ¬ (Commute (a : G) b ∨ ((a : G)*b)^3 = 1)
  other : ∀ a b c : S, a ≠ b → a ≠ c → b ≠ c →
    (c : G) ∉ Subgroup.normalizer (Subgroup.zpowers ((a : G)*b) : Set G)
  lamp : ∀ a b c : S, a ≠ b → a ≠ c → b ≠ c → ¬∃ L : Subgroup G, L.Normal ∧ IsMulCommutative L ∧ (a:G) ∈ L

lemma Long.square (h : Long S) (a : S) : (a:G)*a = 1 := by
  simpa only [h.ord,pow_two] using pow_orderOf_eq_one (a:G)

lemma Long.inv (h : Long S) (a : S) : (a:G)⁻¹ = a :=
  inv_eq_of_mul_eq_one_left (h.square a)

lemma Long.nontrivial (h : Long S) (a : S) : (a:G) ≠ 1 := by
  intro e
  have t := h.ord a
  rw [e,orderOf_one] at t
  contradiction

lemma Long.finite (h : Long S) : Finite S :=
  Nat.finite_of_card_ne_zero (show Nat.card S ≠ 0 by rw [h.three]; decide)

omit [Group G] in
lemma all_three (h : Nat.card S = 3) {a b c : S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (s : S) : s = a ∨ s = b ∨ s = c := by
  let _ : Finite S := Nat.finite_of_card_ne_zero (show Nat.card S ≠ 0 by omega)
  let _ := Fintype.ofFinite S
  have eq : ({a,b,c} : Finset S) = univ := eq_univ_of_card _
    (by simp [ab,ac,bc,← Nat.card_eq_fintype_card,h])
  have t : s ∈ ({a,b,c} : Finset S) := by rw [eq]; exact mem_univ _
  simpa using t

lemma Long.third (h : Long S) {a b : S} (ab : a ≠ b) : ∃ c : S, a ≠ c ∧ b ≠ c := by
  let _ := h.finite
  let _ := Fintype.ofFinite S
  by_contra! no
  have sub : (univ : Finset S) ⊆ {a,b} := by
    intro x _
    by_cases q : a = x
    · simp [q]
    simp [no x q]
  have z := card_le_card sub
  simp [ab,← Nat.card_eq_fintype_card,h.three] at z

lemma Long.norm_gap (h : Long S) {a b c : S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ H : Subgroup G, (a : G) ∈ H ∧ (b : G) ∈ H ∧ (c : G) ∉ H := by
  let H := Subgroup.normalizer (Subgroup.zpowers ((a : G)*b) : Set G)
  have both (u : S) (q : (u:G)*((a:G)*b)*(u:G)⁻¹ = ((a:G)*b)⁻¹) : (u : G) ∈ H := by
    rw [show H = Subgroup.normalizer (Subgroup.zpowers ((a : G)*b) : Set G) from rfl,
      Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
    simp only [MonoidHom.coe_coe,MulAut.conj_apply,q,Subgroup.zpowers_inv]
  refine ⟨H,both a ?_,both b ?_,h.other a b c ab ac bc⟩
  · rw [mul_inv_rev,h.inv,h.inv,← mul_assoc,h.square,one_mul]
  rw [mul_inv_rev,h.inv,h.inv,mul_assoc,mul_assoc,h.square,mul_one]

lemma Long.no_rotation (h : Long S) {a b c : S} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (q : (c:G)*((a:G)*b)*c = (a:G)*b ∨ (c:G)*((a:G)*b)*c = ((a:G)*b)⁻¹) : False := by
  apply h.other a b c ab ac bc
  rw [Subgroup.mem_normalizer_iff_map_conj_eq,MonoidHom.map_zpowers]
  rcases q with e|e <;> simp only [MonoidHom.coe_coe,MulAut.conj_apply,h.inv,e,Subgroup.zpowers_inv]


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

lemma Long.stable (h : Long S) (s : S) (T : Set G)
    (act : ∀ t ∈ T, (s:G)*t*s ∈ Subgroup.closure T) :
    (s:G) ∈ Subgroup.normalizer (Subgroup.closure T : Set G) := by
  let L := Subgroup.closure T
  have sub : L.map (MulAut.conj (s:G)).toMonoidHom ≤ L := by
    unfold L
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    change (s:G)*x*(s:G)⁻¹ ∈ Subgroup.closure T
    rw [h.inv]
    exact act x hx
  have forward (x : G) (hx : x ∈ L) : (s:G)*x*(s:G)⁻¹ ∈ L := sub ⟨x,hx,rfl⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  refine ⟨forward x,fun hx => ?_⟩
  have r := forward _ hx
  rw [h.inv,← mul_assoc,← mul_assoc,h.square,one_mul,mul_assoc,h.square,mul_one] at r
  exact r

lemma Long.klein (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (rel : ((a:G)*b)^2 = (c:G)*a*c) : False := by
  let q := ((a:G)*b)^2
  have qi : q⁻¹ = q := by
    unfold q
    rw [rel,mul_inv_rev,mul_inv_rev,h.inv,h.inv,mul_assoc]
  have rev : ((b:G)*a)^2 = q := by
    refine Eq.trans ?_ qi
    simp only [q,← inv_pow,mul_inv_rev,h.inv]
  have aq : (a:G)*q*a = q := by
    calc
      _ = ((b:G)*a)^2 := by simp only [q,pow_two,← mul_assoc,h.square,one_mul]
      _ = q := rev
  have acm : (a:G)*q = q*a := by
    simpa only [mul_assoc,h.square,mul_one] using congrArg (· * (a:G)) aq
  have ba : (b:G)*a*b = (a:G)*q := by simp only [q,pow_two,← mul_assoc,h.square,one_mul]
  have bq : (b:G)*q*b = q := by
    calc
      _ = ((b:G)*a)^2 := by simp only [q,pow_two,mul_assoc,h.square,mul_one]
      _ = q := rev
  have cq : (c:G)*q*c = (a:G) := by
    unfold q
    rw [rel,← mul_assoc,← mul_assoc,h.square,one_mul,mul_assoc,h.square,mul_one]
  let T : Set G := {(a:G),q}
  let L := Subgroup.closure T
  have l : (a:G) ∈ L := Subgroup.subset_closure (by simp [T])
  have r : q ∈ L := Subgroup.subset_closure (by simp [T])
  have comm : IsMulCommutative L := by
    apply Subgroup.isMulCommutative_closure
    intro x hx y hy
    simp only [T,Set.mem_insert_iff,Set.mem_singleton_iff] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · rfl
    · exact acm
    · exact acm.symm
    rfl
  have norm : L.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_le_iff.mp
    rw [← h.gen]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    let s : S := ⟨g,hg⟩
    change (s:G) ∈ Subgroup.normalizer (L : Set G)
    rcases all_three h.three ab ac bc s with sa|sb|sc
    · rw [sa]
      exact Subgroup.le_normalizer l
    · rw [sb]
      apply h.stable b T
      intro t ht
      rcases (show t = (a:G) ∨ t = q by simpa [T] using ht) with rfl|rfl
      · rw [ba]
        exact L.mul_mem l r
      rw [bq]
      exact r
    rw [sc]
    apply h.stable c T
    intro t ht
    rcases (show t = (a:G) ∨ t = q by simpa [T] using ht) with rfl|rfl
    · rw [← rel]
      exact r
    rw [cq]
    exact l
  exact h.lamp _ _ _ ab ac bc ⟨L,norm,comm,l⟩


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

lemma Long.double (h : Long S) (ab : a ≠ b) (w : (a:G)*b = 1) : False := by
  have inv : (a:G)⁻¹ = b := inv_eq_of_mul_eq_one_right w
  rw [h.inv] at inv
  exact ab (Subtype.ext inv)

lemma Long.four (h : Long S) (ab : a ≠ b) (w : (a:G)*b*a*b = 1) : False := by
  have eq : ((a:G)*b)*((a:G)*b) = 1 := by rw [← mul_assoc,w]
  have rev := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,h.inv,h.inv] at rev
  exact h.pair a b ab (.inl rev.symm)

lemma Long.six (h : Long S) (ab : a ≠ b) (w : (a:G)*b*a*b*a*b = 1) : False := by
  apply h.pair a b ab
  right
  simpa only [pow_succ,pow_zero,one_mul,← mul_assoc] using w

lemma Long.ring (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : (a:G)*b*c*a*b*c = 1) : False := by
  apply h.no_rotation ab ac bc
  right
  apply inv_eq_of_mul_eq_one_right _ |>.symm
  simpa only [← mul_assoc] using w

lemma Long.flats (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : (a:G)*b*a*c*b*c = 1) : False := by
  apply h.no_rotation ac ab bc.symm
  left
  have eq : (a:G)*b*a*(c*b*c) = 1 := by simpa only [← mul_assoc] using w
  have f := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,mul_inv_rev,h.inv,h.inv,← mul_assoc] at f
  calc
    _ = (a:G)*(a*b*a)*c*b := by simp only [← mul_assoc,h.square,one_mul]
    _ = _ := by rw [← f, mul_assoc (a:G), mul_assoc ((c:G)*b), h.square, mul_one, mul_assoc, mul_assoc, h.square, mul_one]

lemma Long.sevenA (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (w : (a:G)*b*a*b*c*a*c = 1) : False := by
  have eq : ((a:G)*b)^2*(c*a*c) = 1 := by simpa only [pow_two,← mul_assoc] using w
  have f := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,mul_inv_rev,h.inv,h.inv,← mul_assoc] at f
  exact h.klein ab ac bc f.symm

lemma Long.sevenB (h : Long S) (ab : a ≠ b) (_ac : a ≠ c) (_bc : b ≠ c)
    (w : (a:G)*b*a*c*a*b*c = 1) : False := by
  have eq : (a:G)*b*a*c*(a*b*c) = 1 := by simpa only [← mul_assoc] using w
  have f := inv_eq_of_mul_eq_one_left eq
  rw [mul_inv_rev,mul_inv_rev,h.inv,h.inv,h.inv,← mul_assoc] at f
  have t : (c:G)*a*b*a*c = (b:G)*a := by
    calc
      _ = (c:G)*(a*b*a*c) := by simp only [← mul_assoc]
      _ = _ := by rw [← f]; simp only [← mul_assoc,h.square,one_mul]
  have i : ((b:G)*a)⁻¹ = b*a := by
    rw [← t]
    simp only [mul_inv_rev,h.inv,mul_assoc]
  rw [mul_inv_rev,h.inv,h.inv] at i
  exact h.pair _ _ ab (.inl i)

lemma singleton_letter (H : Subgroup G) {l r x : G} (hl : l ∈ H) (hr : r ∈ H)
    (hx : x ∉ H) (w : l*x*r = 1) : False := by
  apply hx
  have f : r⁻¹ = l*x := inv_eq_of_mul_eq_one_left w
  simpa only [f,inv_mul_cancel_left] using H.mul_mem (H.inv_mem hl) (H.inv_mem hr)

lemma peel (h : Long S) (a : S) {w : G} (eq : (a:G)*w*a = 1) : w = 1 := by
  have f := inv_eq_of_mul_eq_one_left eq
  rw [h.inv] at f
  exact mul_left_cancel (show (a:G)*w = a*1 by rw [mul_one,← f])



end
end Gillibert.Line
end

section
namespace Gillibert.Line
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

def Avoid (p : S) (u : G) (k : ℕ) : Prop :=
  ∀ l : List S, l.length ≤ k → (p::l).IsChain (· ≠ ·) →
    u * (l.map Subtype.val).prod ≠ 1

lemma stop {p : S} {u : G} (ne : u ≠ 1) : Avoid p u 0 := by
  intro l hl _
  have : l = [] := by simpa using hl
  simpa [this] using ne

lemma fork {u : G} {k : ℕ} (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ne : u ≠ 1) (l : Avoid b (u*b) k) (r : Avoid c (u*c) k) :
    Avoid a u (k+1) := by
  rintro (_|⟨s,t⟩) ht ch
  · simpa using ne
  have next := List.isChain_cons_cons.mp ch
  have size : t.length ≤ k := by simpa using ht
  simp only [List.map_cons,List.prod_cons,← mul_assoc]
  rcases all_three h.three ab ac bc s with sa|sb|sc
  · exact (next.1 sa.symm).elim
  · subst s; exact l t size next.2
  subst s; exact r t size next.2

lemma rotate {u v : G} (ne : v * u ≠ 1) : u * v ≠ 1 := fun q => ne (mul_eq_one_comm.mp q)

lemma strip_ends (h : Long S) (a : S) {w : G} (ne : w ≠ 1) : (a:G)*w*a ≠ 1 :=
  fun eq => ne (peel h a eq)

lemma gap (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (l r : G) (hl : ∀ H : Subgroup G, (a:G) ∈ H → (b:G) ∈ H → l ∈ H)
    (hr : ∀ H : Subgroup G, (a:G) ∈ H → (b:G) ∈ H → r ∈ H) : l*c*r ≠ 1 := by
  obtain ⟨H,ma,mb,nc⟩ := h.norm_gap ab ac bc
  exact singleton_letter H (hl H ma mb) (hr H ma mb) nc


end
end Gillibert.Line
end

section
/-! Case split on the two possible continuations at each step of a reduced
word. Line/words.py emits these terms, all checked by the Lean kernel. -/
namespace Gillibert.Line
open scoped Classical
noncomputable section

variable {G : Type} [Group G] {S : Set G} {a b c : S}

private lemma start_abab (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid b ((a:G)*(b:G)*(a:G)*(b:G)) 3 :=
  (fork h ab.symm bc ac
    (h.four ab)
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)) (h.nontrivial a)))))
      (fork h ab.symm bc ac
        (h.six ab)
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(b:G)*(a:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)) (h.nontrivial b))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)*(a:G)*(b:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb) ma) mb)) (fun H ma mb => H.one_mem)))))
      (fork h ac.symm bc.symm ab
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)*(a:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb) ma)) (fun H ma mb => H.one_mem)))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((b:G)*(a:G)*(b:G)*(a:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem mb ma) mb) ma)) (fun H ma mb => H.one_mem))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)*(a:G)) ((b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb) ma)) (fun H ma mb => mb))))))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)) ((1:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)) (fun H ma mb => H.one_mem)))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)) ((b:G)*(c:G)) (fun H mb mc => mb) (fun H mb mc => (H.mul_mem mb mc))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)) ((a:G)*(b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)) (fun H ma mb => (H.mul_mem ma mb)))))
        (stop (h.sevenA ab ac bc)))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)*(b:G)) ((b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)) (fun H ma mb => mb)))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem mb mc)))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(a:G)) (v:=(b:G)*(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA bc ab.symm ac.symm))))))))

private lemma start_abac (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid c ((a:G)*(b:G)*(a:G)*(c:G)) 3 :=
  (fork h ac.symm bc.symm ab
    (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem ma mc))))
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)) ((c:G)) (fun H mb mc => mb) (fun H mb mc => mc)))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)) ((a:G)*(b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem ma mb) ma)) (fun H ma mb => (H.mul_mem ma mb))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(c:G)*(a:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(c:G)) (h.nontrivial c))))))))
        (stop (h.sevenB ab ac bc)))
      (fork h ac.symm bc.symm ab
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((a:G)*(c:G)*(a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem (H.mul_mem (H.mul_mem ma mc) ma) mc))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((1:G)) ((a:G)*(c:G)*(a:G)*(c:G)) (fun H ma mc => H.one_mem) (fun H ma mc => (H.mul_mem (H.mul_mem (H.mul_mem ma mc) ma) mc)))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)) (v:=(a:G)*(c:G)*(a:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ac ab bc.symm)))))))
    (fork h ab.symm bc ac
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)) ((b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem ma mb) ma)) (fun H ma mb => mb)))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(a:G)*(c:G)) (h.double ac)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)*(a:G)) ((b:G)*(a:G)*(b:G)) (fun H ma mb => (H.mul_mem (H.mul_mem ma mb) ma)) (fun H ma mb => (H.mul_mem (H.mul_mem mb ma) mb)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(a:G)*(c:G)*(b:G)) (v:=(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ac ab bc.symm))))))
      (fork h ac.symm bc.symm ab
        (h.flats ab ac bc)
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(a:G)*(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)) ((c:G)*(b:G)*(c:G)) (fun H mb mc => mb) (fun H mb mc => (H.mul_mem (H.mul_mem mc mb) mc)))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(a:G)*(c:G)*(b:G)*(c:G)) (v:=(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ab.symm bc ac))))))))

private lemma start_abca (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid a ((a:G)*(b:G)*(c:G)*(a:G)) 3 :=
  (fork h ab ac bc
    (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)) (h.double bc)))
    (fork h ab.symm bc ac
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)) ((a:G)*(b:G)) (fun H ma mb => (H.mul_mem ma mb)) (fun H ma mb => (H.mul_mem ma mb))))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(a:G)) (h.double ac.symm)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)) ((a:G)*(b:G)*(a:G)*(b:G)) (fun H ma mb => (H.mul_mem ma mb)) (fun H ma mb => (H.mul_mem (H.mul_mem (H.mul_mem ma mb) ma) mb)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)) (v:=(a:G)*(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ab ac bc))))))
      (fork h ac.symm bc.symm ab
        (h.ring ab ac bc)
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)*(c:G)) ((b:G)*(c:G)) (fun H mb mc => (H.mul_mem mb mc)) (fun H mb mc => (H.mul_mem mb mc)))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(a:G)) (v:=(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB bc ab.symm ac.symm)))))))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((c:G)*(a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem (H.mul_mem mc ma) mc))))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)*(c:G)) ((c:G)) (fun H mb mc => (H.mul_mem mb mc)) (fun H mb mc => mc)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(a:G)*(c:G)) (v:=(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ab ac bc)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ac ab bc.symm ((a:G)) ((c:G)*(a:G)*(c:G)*(a:G)*(c:G)) (fun H ma mc => ma) (fun H ma mc => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem mc ma) mc) ma) mc))))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(a:G)*(c:G)) (v:=(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.flats ab.symm bc ac))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(a:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h c (w:=(a:G)) (h.nontrivial a))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)) (v:=(c:G)*(a:G)*(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ac.symm bc.symm ab))))))))

private lemma start_abcb (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid b ((a:G)*(b:G)*(c:G)*(b:G)) 3 :=
  (fork h ab.symm bc ac
    (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem mb mc) mb))))
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)) (h.nontrivial c)))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h ab ac bc ((a:G)*(b:G)) ((b:G)*(a:G)*(b:G)) (fun H ma mb => (H.mul_mem ma mb)) (fun H ma mb => (H.mul_mem (H.mul_mem mb ma) mb))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(b:G)*(a:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((c:G)*(b:G)) ((1:G)) (fun H mb mc => (H.mul_mem mc mb)) (fun H mb mc => H.one_mem))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)) (v:=(b:G)*(c:G)*(b:G)*(a:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB bc ab.symm ac.symm))))))
      (fork h ac.symm bc.symm ab
        (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(b:G)) (v:=(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.flats ac ab bc.symm))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((b:G)*(c:G)*(b:G)) ((c:G)) (fun H mb mc => (H.mul_mem (H.mul_mem mb mc) mb)) (fun H mb mc => mc))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(b:G)*(a:G)*(c:G)) (v:=(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenB ab.symm bc ac)))))))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem (H.mul_mem mb mc) mb) mc))))
      (fork h ab ac bc
        (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(c:G)) (h.four bc)))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)) (v:=(b:G)*(c:G)*(b:G)*(c:G)*(a:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA bc ab.symm ac.symm)))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (rotate (u:=(a:G)*(b:G)*(c:G)*(b:G)) (v:=(c:G)*(a:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (h.sevenA ac.symm bc.symm ab))))))
      (fork h ab.symm bc ac
        (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)*(c:G)*(b:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem mb mc) mb) mc) mb))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)*(c:G)*(b:G)*(c:G)*(b:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h b (w:=(c:G)*(b:G)*(c:G)) (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h c (w:=(b:G)) (h.nontrivial b))))))))
        (stop (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)*(b:G)*(c:G)*(b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem (H.mul_mem mb mc) mb) mc) mb) mc))))))))

private lemma start_ab (h : Long S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Avoid b ((a:G)*(b:G)) 5 :=
  (fork h ab.symm bc ac
    (h.double ab)
    (fork h ab ac bc
      (by simpa only [← mul_assoc,one_mul,mul_one] using (strip_ends h a (w:=(b:G)) (h.nontrivial b)))
      (start_abab h ab ac bc)
      (start_abac h ab ac bc))
    (fork h ac.symm bc.symm ab
      (by simpa only [← mul_assoc,one_mul,mul_one] using (gap h bc ab.symm ac.symm ((1:G)) ((b:G)*(c:G)) (fun H mb mc => H.one_mem) (fun H mb mc => (H.mul_mem mb mc))))
      (start_abca h ab ac bc)
      (start_abcb h ab ac bc)))

theorem Long.short (h : Long S) (l : List S) (ne : l ≠ []) (len : l.length ≤ 7)
    (ch : l.IsChain (· ≠ ·)) : (l.map Subtype.val).prod ≠ 1 := by
  rcases l with _|⟨a,_|⟨b,t⟩⟩
  · contradiction
  · simpa using h.nontrivial a
  obtain ⟨ab,hb⟩ := List.isChain_cons_cons.mp ch
  obtain ⟨c,ac,bc⟩ := h.third ab
  have bound : t.length ≤ 5 := by simp at len; omega
  simpa only [List.map_cons,List.prod_cons,mul_assoc] using start_ab h ab ac bc t bound hb


end
end Gillibert.Line
end

section
namespace Gillibert.Line
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {B : Finset E}

def Ample (I : P → E → Prop) (B : Finset E) : Prop :=
  ∀ p ∈ points I B, 2 ≤ (part I B p).card

variable [Fintype E]

lemma Ample.size (h : Ample I B) (m : Mesh I) : (points I B).card ≤ B.card := by
  have t : ∑ p, (if p ∈ points I B then 2 else (0 : ℕ)) ≤
      ∑ p, (part I B p).card := by
    refine sum_le_sum fun p _ => ?_
    split
    · exact h p ‹_›
    exact Nat.zero_le _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,balance I m] at t
  omega

lemma ample_of_even (u : Vectors E) (even : checks I u = 0) :
    Ample I (univ.filter fun e => u e = 1) := by
  let B := univ.filter fun e => u e = 1
  have off : ∀ e ∉ B, u e = 0 := fun e he =>
    (casesF (u e)).resolve_right fun q => he (mem_filter.mpr ⟨mem_univ _,q⟩)
  intro x hx
  have pos : 0 < (part I B x).card := mem_points.mp hx
  change 2 ≤ (part I B x).card
  by_contra! low
  obtain ⟨e,he⟩ := card_eq_one.mp (show (part I B x).card = 1 by omega)
  have heB := (mem_part.mp (show e ∈ part I B x by rw [he]; simp)).1
  have t := local_checks I B off x
  rw [even,he,sum_singleton,(mem_filter.mp heB).2] at t
  exact zero_ne_one t

variable {G : Type} [Group G] {S : Set G} [Fintype G]
variable {B' : Finset (Vertex G S)}

lemma Ample.step (h : Ample incident B') {x : G} {t : S} (e : point t x ∈ B') :
    ∃ s : S, t ≠ s ∧ point s x ∈ B' := by
  have i : incident x (point t x) := rfl
  have a := h x (on_support e i)
  by_contra! no
  have sub : part incident B' x ⊆ {point t x} := by
    intro v hv
    obtain ⟨b,i⟩ := mem_part.mp hv
    change point v.1 x = v at i
    by_cases q : t = v.1
    · rw [q,i]
      exact mem_singleton_self _
    exact (no v.1 q (i.symm ▸ b : point v.1 x ∈ B')).elim
  have := card_le_card sub
  rw [card_singleton] at this
  omega

lemma Long.ray (h : Long S) (a : Ample incident B') (k : ℕ) (bound : k ≤ 7)
    (x : G) (t : S) (e : point t x ∈ B') :
    ∃ U : Finset G, U ⊆ points incident B' ∧ U.card = k+1 ∧
      ∀ y ∈ U, ∃ l : List S, l.length ≤ k ∧ (t::l).IsChain (· ≠ ·) ∧ x = (l.map Subtype.val).prod * y := by
  have ix : incident x (point t x) := rfl
  have here := on_support e ix
  induction k generalizing x t with
  | zero =>
    refine ⟨{x},singleton_subset_iff.mpr here,rfl,?_⟩
    intro y hy
    refine ⟨[],le_rfl,by simp,?_⟩
    simp [mem_singleton.mp hy]
  | succ k ih =>
    obtain ⟨s,ts,b⟩ := a.step e
    have e' : point s (byTag s x) ∈ B' := by rw [byTag,← point_step]; exact b
    obtain ⟨U,sub,card,r⟩ := ih (by omega) _ _ e' rfl (on_support e' (show incident _ _ from rfl))
    have nw (y) (hy : y ∈ U) :
        ∃ l : List S, l ≠ [] ∧ l.length ≤ k+1 ∧ (t::l).IsChain (· ≠ ·) ∧ x = (l.map Subtype.val).prod * y := by
      obtain ⟨l,len,ch,q⟩ := r y hy
      refine ⟨s::l,List.cons_ne_nil _ _,Nat.succ_le_succ len,List.isChain_cons_cons.mpr ⟨ts,ch⟩,?_⟩
      rw [List.map_cons,List.prod_cons,mul_assoc,← q]
      change x = (s:G)*(s*x)
      rw [← mul_assoc,h.square,one_mul]
    have fresh : x ∉ U := by
      intro hx
      obtain ⟨l,ne,len,ch,q⟩ := nw x hx
      exact h.short l ne (len.trans bound) ch.tail (mul_right_cancel (q.symm.trans (one_mul _).symm))
    refine ⟨insert x U,insert_subset here sub,by rw [card_insert_of_notMem fresh,card],?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|u
    · exact ⟨[],Nat.zero_le _,by simp,by simp⟩
    obtain ⟨l,_,a,b,c⟩ := nw y u
    exact ⟨l,a,b,c⟩

variable [Fintype (Vertex G S)]

theorem Long.girth (h : Long S) : AtLeast (incident (S:=S)) 8 := by
  intro u even ne
  let D := univ.filter fun e => u e = 1
  have a := ample_of_even u even
  have ex : ∃ v, u v = 1 := by
    by_contra! no
    exact ne (funext fun v => (casesF (u v)).resolve_right (no v))
  obtain ⟨v,hv⟩ := ex
  obtain ⟨x,hx⟩ := pt_covers v
  have start : point v.1 x ∈ D := by rw [hx]; exact mem_filter.mpr ⟨mem_univ _,hv⟩
  obtain ⟨U,sub,c,_⟩ := h.ray a 7 le_rfl _ _ start
  exact (show 8 ≤ U.card by omega).trans ((card_le_card sub).trans (a.size (tagMesh h.three h.ord)))


end
end Gillibert.Line
end


section
/-! Elementary incidence identities for the terminal reduction. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

lemma positive : x ∈ points I B ↔ 0 < degree I B x := mem_points

lemma absent (n : x ∉ points I B) : degree I B x = 0 := by
  by_contra! h
  exact n (positive.mpr (Nat.pos_of_ne_zero h))

lemma witness (h : x ∈ points I B) : ∃ e ∈ B, I x e := by
  obtain ⟨i,hi⟩ := card_pos.mp (mem_points.mp h)
  exact ⟨i,(mem_part.mp hi).1,(mem_part.mp hi).2⟩

lemma on_union : x ∈ points I (A ∪ B) ↔ x ∈ points I A ∨ x ∈ points I B := by
  constructor
  · intro h
    obtain ⟨e,he,hx⟩ := witness h
    exact (mem_union.mp he).imp (fun a => on_support a hx) (fun b => on_support b hx)
  rintro (a|b)
  · exact points_mono I subset_union_left a
  exact points_mono I subset_union_right b

omit [Fintype P] in
lemma add_degree (h : Disjoint A B) (p : P) :
    degree I (A ∪ B) p = degree I A p + degree I B p := by
  simp only [degree,part,filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))

omit [Fintype P] in
lemma sub_degree (s : A ⊆ B) (p : P) :
    degree I B p = degree I A p + degree I (B \ A) p := by
  have q := add_degree (I:=I) (show Disjoint A (B \ A) from
      disjoint_left.mpr fun _ ai bi => (mem_sdiff.mp bi).2 ai) p
  rwa [union_sdiff_of_subset s] at q

omit [Fintype P] in
lemma degree_mono (I : P → E → Prop) (s : A ⊆ B) (p : P) :
    degree I A p ≤ degree I B p := by
  exact card_le_card (filter_subset_filter _ s)

omit [Fintype P] in
lemma degree_empty (I : P → E → Prop) (p : P) :
    degree I ∅ p = 0 := by simp [degree,part]

lemma join (a : Connected I A) (b : Connected I B)
    (u : x ∈ points I A) (v : x ∈ points I B) : Connected I (A ∪ B) := by
  intro f hf p hp q hq
  have go (y : P) (hy : y ∈ points I (A ∪ B)) : f y = f x := by
    rcases on_union.mp hy with l|r
    · exact a f (fun i hi => hf i (mem_union_left _ hi)) _ l _ u
    exact b f (fun i hi => hf i (mem_union_right _ hi)) _ r _ v
  exact (go p hp).trans (go q hq).symm

/-- Two sites lie in the same component, allowing equality off the support. -/
def Same (I : P → E → Prop) (B : Finset E) (x y : P) : Prop :=
  ∀ f, ConstantOn I B f → f x = f y

omit [Fintype P] in
lemma Same.refl (I : P → E → Prop) (B : Finset E) (x : P) : Same I B x x :=
  fun _ _ => rfl

omit [Fintype P] in
lemma Same.symm (h : Same I B x y) : Same I B y x := fun f hf => (h f hf).symm

omit [Fintype P] in
lemma Same.trans (h : Same I B x y) (k : Same I B y z) : Same I B x z :=
  fun f hf => (h f hf).trans (k f hf)

omit [Fintype P] in
lemma Same.mono (h : Same I A x y) (s : A ⊆ B) : Same I B x y :=
  fun f hf => h f (fun i hi => hf i (s hi))

omit [Fintype P] in
lemma Same.edge (h : e ∈ B) (a : I x e) (b : I y e) : Same I B x y :=
  fun _ hf => hf e h x y a b

lemma same_of_conn (h : Connected I B) (a : x ∈ points I B) (b : y ∈ points I B) :
    Same I B x y := fun f hf => h f hf x a y b

/-- A nonempty simple path described by its degree conditions. -/
structure Stroke (I : P → E → Prop) (B : Finset E) (x y : P) : Prop where
  link : Connected I B
  ne : x ≠ y
  first : degree I B x = 1
  last : degree I B y = 1
  mid : ∀ p, p ≠ x → p ≠ y → degree I B p = 0 ∨ degree I B p = 2

lemma Stroke.left (h : Stroke I B x y) : x ∈ points I B :=
  positive.mpr (by rw [h.first]; decide)

lemma Stroke.right (h : Stroke I B x y) : y ∈ points I B :=
  positive.mpr (by rw [h.last]; decide)

lemma Stroke.same (h : Stroke I B x y) : Same I B x y :=
  same_of_conn h.link h.left h.right

lemma Stroke.two (h : Stroke I B x y)
    (a : p ∈ points I B) (ax : p ≠ x) (ay : p ≠ y) : degree I B p = 2 :=
  (h.mid p ax ay).resolve_left (Nat.ne_of_gt (positive.mp a))

/-- The nonzero part of a connected 2-regular subgraph. -/
structure Ring (I : P → E → Prop) (C : Finset E) : Prop where
  link : Connected I C
  flat : ∀ p, degree I C p = 0 ∨ degree I C p = 2

lemma Ring.two (h : Ring I C) (a : p ∈ points I C) : degree I C p = 2 :=
  (h.flat p).resolve_left (Nat.ne_of_gt (positive.mp a))

variable [Fintype E]

lemma cap (m : Mesh I) (B : Finset E) (p : P) : degree I B p ≤ 3 := part_three I m B p

lemma full_edge (m : Mesh I) (h : degree I B x = 3) (a : I x e) : e ∈ B := by
  by_contra n
  have d := degree_add (I:=I) n x
  rw [if_pos a,h] at d
  have := cap m (insert e B) x
  omega

lemma degree_of_all (m : Mesh I) (a : ∀ e, I x e → e ∈ B) : degree I B x = 3 := by
  rcases full_or_gap m x B with h|⟨i,n,g⟩
  · exact h
  exact (n (a i g)).elim

lemma disj_of_points (m : Mesh I) (a : Disjoint (points I A) (points I B)) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u,_,_,all⟩ := tips_pair m i
  have h : I u i := (all u).mpr (.inl rfl)
  exact disjoint_left.mp a (on_support hi h) (on_support hj h)



end
end Gillibert.Harbor
end

section
/-! Maximum coverage for connected trails. All comparisons are in the ambient mesh. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E]

def covered (I : P → E → Prop) (B : Finset E) :=
  Finset.univ.filter (fun e => ∃ p ∈ points I B, I p e)

lemma seen : e ∈ covered I B ↔ ∃ p ∈ points I B, I p e := by simp [covered]

lemma covered_mono (I : P → E → Prop) (s : A ⊆ B) : covered I A ⊆ covered I B := by
  intro i hi
  obtain ⟨p,hp,r⟩ := seen.mp hi
  exact seen.mpr ⟨p,points_mono I s hp,r⟩

lemma all_covered : covered I B = univ ↔ Dominates I B := by
  constructor
  · intro h i
    exact seen.mp (h.symm ▸ mem_univ i)
  intro h
  exact eq_univ_of_forall (fun i => seen.mpr (h i))

/-- A nonempty proper maximum coverage. Ties are kept so we can reroute a cycle. -/
structure Best (I : P → E → Prop) (B : Finset E) : Prop where
  link : Connected I B
  few : (odd I B).card ≤ 2
  nonempty : (covered I B).Nonempty
  miss : covered I B ≠ univ
  max : ∀ A, Connected I A → (odd I A).card ≤ 2 → (covered I A).card ≤ (covered I B).card

lemma Best.shift (h : Best I B) (a : Connected I A) (q : (odd I A).card ≤ 2)
    (s : covered I B ⊆ covered I A) : Best I A ∧ covered I A = covered I B := by
  have eq := eq_of_subset_of_card_le s (h.max _ a q)
  refine ⟨⟨a,q,h.nonempty.mono s,?_,?_⟩,eq.symm⟩
  · rw [← eq]
    exact h.miss
  rw [← eq]
  exact h.max

lemma Best.add (h : Best I B) (m : Mesh I) (a : I x e) (n : e ∉ B)
    (v : x ∈ odd I B) : Best I (insert e B) ∧ covered I (insert e B) = covered I B := by
  obtain ⟨y,d⟩ := other m a
  refine h.shift (h.link.grow (odd_support I B v) a) ?_ (covered_mono I (subset_insert _ _))
  have s : odd I (insert e B) ⊆ insert y ((odd I B).erase x) := by
    intro p hp
    by_cases q : p = y
    · exact mem_insert.mpr (.inl q)
    have t : degree I (insert e B) p % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hp)
    rw [degree_add n] at t
    have px : p ≠ x := by
      intro eq
      have u : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp v)
      rw [eq,if_pos a] at t
      omega
    rw [if_neg (fun hi => (d.ends m hi).elim px q),add_zero] at t
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨px,mem_odd.mpr (Nat.odd_iff.mpr t)⟩))
  have r := (card_le_card s).trans (card_insert_le _ _)
  have := card_erase_lt_of_mem v
  have := h.few
  omega

lemma Best.not_closed (h : Best I B) (m : Mesh I) (conn : Conn I) (flat : odd I B = ∅) :
    False := by
  let R := Finset.univ.filter (fun p => ∀ i, I p i → i ∈ covered I B)
  have on (p : P) (a : p ∈ points I B) : p ∈ R :=
    mem_filter.mpr ⟨mem_univ _,fun _ i => seen.mpr ⟨p,a,i⟩⟩
  have live : R.Nonempty := by
    obtain ⟨i,hi⟩ := h.nonempty
    obtain ⟨p,hp,_⟩ := seen.mp hi
    exact ⟨p,on p hp⟩
  have out : Rᶜ.Nonempty := by
    by_contra no
    apply h.miss
    apply eq_univ_of_forall
    intro i
    obtain ⟨p,_,_,hp⟩ := tips_pair m i
    have use : p ∈ R := by
      by_contra n
      exact no ⟨p,mem_compl.mpr n⟩
    exact (mem_filter.mp use).2 i ((hp p).mpr (.inl rfl))
  obtain ⟨i,hi⟩ := card_pos.mp (conn R live out)
  obtain ⟨⟨p,hp,a⟩,q,hq,b⟩ := (crossing I).mp hi
  have d : Edge I i p q := ⟨a,b,fun e => hq (e ▸ hp)⟩
  have nq : q ∉ points I B := fun u => hq (on q u)
  have ni : i ∉ B := fun u => nq (on_support u b)
  obtain ⟨u,hu,iu⟩ := seen.mp ((mem_filter.mp hp).2 i a)
  have eq := (d.ends m iu).resolve_right (fun k => nq (k ▸ hu))
  have use : p ∈ points I B := eq ▸ hu
  have small : (odd I (insert i B)).card ≤ 2 := by
    have sub : odd I (insert i B) ⊆ {p,q} := by
      intro v hv
      have t : Odd (degree I (insert i B) v) := mem_odd.mp hv
      rw [degree_add ni] at t
      by_cases k : I v i
      · simpa only [mem_insert,mem_singleton] using d.ends m k
      rw [if_neg k,add_zero] at t
      have w : v ∈ odd I B := mem_odd.mpr t
      simp [flat] at w
    exact (card_le_card sub).trans (by simp [d.ne])
  have same := (h.shift (h.link.grow use a) small (covered_mono I (subset_insert _ _))).2
  apply hq
  refine mem_filter.mpr ⟨mem_univ _,fun j ij => ?_⟩
  rw [← same]
  exact seen.mpr ⟨q,on_support (mem_insert_self _ _) b,ij⟩

lemma Best.two (h : Best I B) (m : Mesh I) (conn : Conn I) : (odd I B).card = 2 := by
  have pos : 0 < (odd I B).card := card_pos.mpr
    (nonempty_iff_ne_empty.mpr (h.not_closed m conn))
  obtain ⟨k,q⟩ := odd_balance m B
  have := h.few
  omega

/-- Two trivalent sites, with all remaining degrees even. -/
structure Profile (I : P → E → Prop) (B : Finset E) (x y : P) : Prop extends Best I B where
  ne : x ≠ y
  first : degree I B x = 3
  last : degree I B y = 3
  mid : ∀ p, p ≠ x → p ≠ y → degree I B p = 0 ∨ degree I B p = 2

lemma Profile.left (h : Profile I B x y) : x ∈ points I B :=
  positive.mpr (by rw [h.first]; decide)

lemma Profile.right (h : Profile I B x y) : y ∈ points I B :=
  positive.mpr (by rw [h.last]; decide)

lemma exists_best [Nonempty E] (m : Mesh I)
    (no : ¬∃ A, State I A ∧ (odd I A).card ≤ 2) : ∃ B, Best I B := by
  let e := Classical.arbitrary E
  obtain ⟨x,y,n,eq⟩ := tips_pair m e
  have all : ∀ p, I p e → p = x ∨ p = y := fun p => (eq p).mp
  have i : I x e := (eq x).mpr (.inl rfl)
  let T := Finset.univ.filter (fun A => Connected I A ∧ (odd I A).card ≤ 2)
  have ht : {e} ∈ T := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro f hf p hp q hq
      obtain ⟨a,ha,pa⟩ := witness hp
      obtain ⟨b,hb,qb⟩ := witness hq
      rw [mem_singleton.mp ha] at pa
      rw [mem_singleton.mp hb] at qb
      exact hf e (mem_singleton_self e) p q pa qb
    have sub : odd I {e} ⊆ {x,y} := by
      intro p hp
      obtain ⟨a,ha,pa⟩ := witness (odd_support _ _ hp)
      rw [mem_singleton.mp ha] at pa
      simpa only [mem_insert,mem_singleton] using all p pa
    exact (card_le_card sub).trans (by simp [n])
  obtain ⟨B,hB,hmax⟩ := T.exists_max_image (fun A => (covered I A).card) ⟨_,ht⟩
  obtain ⟨a,b⟩ := (mem_filter.mp hB).2
  refine ⟨B,⟨a,b,?_,fun u => no ⟨B,⟨a,all_covered.mp u⟩,b⟩,?_⟩⟩
  · have ne : (covered I {e}).Nonempty :=
      ⟨e,seen.mpr ⟨x,on_support (mem_singleton_self e) i,i⟩⟩
    exact card_pos.mp ((card_pos.mpr ne).trans_le (hmax _ ht))
  exact fun A a b => hmax _ (mem_filter.mpr ⟨mem_univ _,a,b⟩)

lemma exists_profile [Nonempty E] (m : Mesh I) (conn : Conn I)
    (no : ¬∃ A, State I A ∧ (odd I A).card ≤ 2) : ∃ B x y, Profile I B x y := by
  obtain ⟨A,a⟩ := exists_best m no
  let T := Finset.univ.filter (Best I)
  obtain ⟨B,hB,bmax⟩ := T.exists_max_image card
    ⟨A,mem_filter.mpr ⟨mem_univ _,a⟩⟩
  have b := (mem_filter.mp hB).2
  obtain ⟨x,y,n,eq⟩ := card_eq_two.mp (b.two m conn)
  have sat (p : P) (hp : p ∈ odd I B) : degree I B p = 3 := by
    apply degree_of_all m
    intro e i
    by_contra ne
    have add := (b.add m i ne hp).1
    have le := bmax _ (mem_filter.mpr ⟨mem_univ _,add⟩)
    rw [card_insert_of_notMem ne] at le
    omega
  refine ⟨B,x,y,⟨b,n,sat x (by simp [eq]),sat y (by simp [eq]),?_⟩⟩
  intro p px py
  have u : p ∉ odd I B := by simp [eq,px,py]
  have v : degree I B p % 2 ≠ 1 := fun k => u (mem_odd.mpr (Nat.odd_iff.mpr k))
  have := cap m B p
  omega



end
end Gillibert.Harbor
end

section
/-! Extracting a simple path using only the two-color definition of connectivity. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

private inductive Rail (I : P → E → Prop) (x : P) : P → Finset E → Prop
  | start : Rail I x x ∅
  | add {y z : P} {e : E} {D : Finset E} :
      Rail I x y D → Edge I e y z → z ≠ x → z ∉ points I D → Rail I x z (insert e D)

private lemma Rail.pre [Fintype E] (m : Mesh I) (h : Rail I x y A) (a : z ∈ points I A) :
    ∃ B ⊆ A, Rail I x z B := by
  induction h with
  | start =>
    have t := positive.mp a
    rw [degree_empty] at t
    omega
  | @add u v e D h f n q ih =>
    by_cases zv : z = v
    · exact ⟨_,Subset.rfl,zv.symm ▸ h.add f n q⟩
    by_cases zu : z = u
    · exact ⟨_,subset_insert _ _,zu.symm ▸ h⟩
    have old : z ∈ points I D := by
      obtain ⟨i,hi,hz⟩ := witness a
      rcases mem_insert.mp hi with rfl|b
      · exact False.elim ((f.ends m hz).elim zu zv)
      exact on_support b hz
    obtain ⟨S,sub,r⟩ := ih old
    exact ⟨_,sub.trans (subset_insert _ _),r⟩

private def Reach (I : P → E → Prop) (A : Finset E) (x y : P) :=
  ∃ D ⊆ A, Rail I x y D

private lemma Reach.refl (I : P → E → Prop) (A : Finset E) (x : P) : Reach I A x x :=
  ⟨∅,empty_subset _,.start⟩

variable [Fintype E]

private lemma Reach.step (m : Mesh I) (h : Reach I A x y)
    (b : e ∈ A) (u : I y e) (v : I z e) : Reach I A x z := by
  by_cases yz : y = z
  · exact yz ▸ h
  by_cases zx : z = x
  · exact zx.symm ▸ Reach.refl I A x
  obtain ⟨D,s,r⟩ := h
  by_cases q : z ∈ points I D
  · obtain ⟨B,t,hb⟩ := r.pre m q
    exact ⟨B,t.trans s,hb⟩
  exact ⟨_,insert_subset b s,.add r ⟨u,v,yz⟩ zx q⟩

private lemma Rail.shape (m : Mesh I) (h : Rail I x y D) :
    (x = y ∧ D = ∅) ∨ Stroke I D x y := by
  induction h with
  | start => exact .inl ⟨rfl,rfl⟩
  | @add u v e A h f n q ih =>
    have ne : e ∉ A := fun he => q (on_support he f.right)
    have upd (p : P) (pu : p ≠ u) (pv : p ≠ v) :
        degree I (insert e A) p = degree I A p := by
      rw [degree_add ne,if_neg (fun i => (f.ends m i).elim pu pv),add_zero]
    have right : degree I (insert e A) v = 1 := by
      rw [degree_add ne,if_pos f.right,absent q]
    right
    rcases ih with ⟨rfl,rfl⟩|d
    · refine ⟨?_,n.symm,?_,right,?_⟩
      · intro g hg p hp t ht
        obtain ⟨i,hi,hp⟩ := witness hp
        obtain ⟨j,hj,ht⟩ := witness ht
        rw [show i = e from by simpa using hi] at hp
        rw [show j = e from by simpa using hj] at ht
        exact hg e (mem_insert_self _ _) p t hp ht
      · rw [degree_add ne,if_pos f.left,degree_empty]
      intro p px pv
      exact .inl ((upd _ px pv).trans (degree_empty _ _))
    refine ⟨d.link.grow d.right f.left,n.symm,(upd _ d.ne n.symm).trans d.first,right,?_⟩
    intro p px pv
    by_cases pu : p = u
    · right
      rw [pu,degree_add ne,if_pos f.left,d.last]
    rw [upd p pu pv]
    exact d.mid p px pu

lemma stroke_of_same (m : Mesh I) (a : Same I A x y) (n : x ≠ y) :
    ∃ D ⊆ A, Stroke I D x y := by
  let f : P → Bit := fun p => if Reach I A x p then 1 else 0
  have const : ConstantOn I A f := by
    intro e he p q hp hq
    have eq : Reach I A x p ↔ Reach I A x q :=
      ⟨fun h => h.step m he hp hq,fun h => h.step m he hq hp⟩
    simp [f,eq]
  have yes : Reach I A x y := by
    by_contra no
    simpa [f,Reach.refl I A x,no] using a f const
  obtain ⟨D,s,r⟩ := yes
  exact ⟨D,s,(r.shape m).resolve_left (fun h => n h.1)⟩

lemma Stroke.strict (h : Stroke I D x y) (m : Mesh I)
    (a : z ∈ points I D) (zx : z ≠ x) (zy : z ≠ y) :
    ∃ A ⊆ D, A.card < D.card ∧ Stroke I A y z := by
  obtain ⟨A,s,r⟩ := stroke_of_same m (same_of_conn h.link h.right a) zy.symm
  refine ⟨_,s,card_lt_card ⟨s,?_⟩,r⟩
  intro t
  have u := degree_mono I s x
  have v := degree_mono I t x
  have w := h.first
  rcases r.mid x h.ne zx.symm <;> omega



end
end Gillibert.Harbor
end

section
/-! Removing a simple path between both branches leaves one or two cycles. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F : Finset E}

structure Candidate (I : P → E → Prop) (B D : Finset E) (x y : P) : Prop
    extends Profile I B x y where
  road : Stroke I D x y
  sub : D ⊆ B

structure Frame (I : P → E → Prop) (B D C F : Finset E) (x y : P) : Prop
    extends Candidate I B D x y where
  ring : Ring I C
  other : Ring I F
  sep : Disjoint (points I C) (points I F)
  center : x ∈ points I C
  place : y ∈ points I C ∨ y ∈ points I F
  far : F = ∅ ∨ y ∈ points I F
  residual : B \ D = C ∪ F

lemma Candidate.rest (h : Candidate I B D x y) :
    x ∈ points I (B \ D) ∧ y ∈ points I (B \ D) ∧
    (∀ p : P, degree I (B \ D) p = 0 ∨ degree I (B \ D) p = 2) ∧
    (∀ p ∈ points I D, p ∈ points I (B \ D) → p = x ∨ p = y) := by
  have eq := sub_degree (I:=I) h.sub
  have l := eq x
  have r := eq y
  rw [h.first,h.road.first] at l
  rw [h.last,h.road.last] at r
  refine ⟨positive.mpr (by omega),positive.mpr (by omega),?_,?_⟩
  · intro p
    by_cases px : p = x
    · subst p
      omega
    by_cases py : p = y
    · subst p
      omega
    have := eq p
    rcases h.mid p px py with _|_ <;> rcases h.road.mid p px py with _|_ <;> omega
  intro p hp hq
  by_contra! no
  have z := h.road.two hp no.1 no.2
  have d := eq p
  have t := positive.mp hq
  rcases h.mid p no.1 no.2 <;> omega

omit [Fintype E] in
lemma ring_piece (c : Connected I C)
    (a : ∀ p : P, degree I (C ∪ F) p = 0 ∨ degree I (C ∪ F) p = 2)
    (d : Disjoint C F) (s : Disjoint (points I C) (points I F)) : Ring I C := by
  refine ⟨c,fun p => ?_⟩
  by_cases hp : p ∈ points I C
  · have no : p ∉ points I F := fun hf => disjoint_left.mp s hp hf
    have eq := add_degree (I:=I) d p
    rw [absent no,add_zero] at eq
    rw [← eq]
    exact a p
  exact .inl (absent hp)

lemma Candidate.split (h : Candidate I B D x y) (m : Mesh I) :
    ∃ C F, Frame I B D C F x y := by
  let R := B \ D
  obtain ⟨hx,hy,flat,meet⟩ := h.rest
  let C := R.filter (fun i => ∃ p, I p i ∧ Same I R x p)
  let F := R \ C
  have sub : C ⊆ R := filter_subset _ _
  have union : C ∪ F = R := union_sdiff_of_subset sub
  have yes (p : P) (hp : p ∈ points I C) : Same I R x p := by
    obtain ⟨i,hi,ip⟩ := witness hp
    obtain ⟨r,q,iq,s⟩ := mem_filter.mp hi
    exact s.trans (.edge r iq ip)
  have no (p : P) (hp : p ∈ points I F) : ¬ Same I R x p := by
    obtain ⟨i,hi,ip⟩ := witness hp
    obtain ⟨r,n⟩ := mem_sdiff.mp hi
    exact fun a => n (mem_filter.mpr ⟨r,p,ip,a⟩)
  have sep : Disjoint (points I C) (points I F) :=
    disjoint_left.mpr fun p hp hq => no p hq (yes p hp)
  have xC : x ∈ points I C := by
    have hx : x ∈ points I (C ∪ F) := by rw [union]; exact hx
    exact (on_union.mp hx).resolve_right (fun a => no x a (.refl _ _ _))
  have pos : y ∈ points I C ∨ y ∈ points I F := by
    rw [← on_union,union]
    exact hy
  have linkC : Connected I C := by
    intro f hf p hp q hq
    let g : P → Bit := fun z => if Same I R x z then f z else 0
    have const : ConstantOn I R g := by
      intro i hi u v iu iv
      have e : Same I R u v := .edge hi iu iv
      by_cases a : Same I R x u
      · have ci : i ∈ C := mem_filter.mpr ⟨hi,u,iu,a⟩
        simp only [g,if_pos a,if_pos (a.trans e)]
        exact hf i ci u v iu iv
      have b : ¬ Same I R x v := fun s => a (s.trans e.symm)
      simp [g,a,b]
    simpa [g,yes p hp,yes q hq] using ((yes p hp).symm.trans (yes q hq)) g const
  have contact (p : P) (hp : p ∈ points I D) (hq : p ∈ points I F) : p = y := by
    have pr : p ∈ points I R := points_mono I sdiff_subset hq
    exact (meet p hp pr).resolve_left (fun px => no p hq (px.symm ▸ Same.refl I R x))
  have anchored (f : P → Bit) (hf : ConstantOn I F f) (p : P) (hp : p ∈ points I F) :
      f p = f y := by
    let g : P → Bit := fun z => if z ∈ points I F then f z else f y
    have fixed (v : P) (a : v ∈ points I D) : g v = f y := by
      by_cases vF : v ∈ points I F
      · exact (if_pos vF).trans (congrArg f (contact v a vF))
      exact if_neg vF
    have const : ConstantOn I B g := by
      intro i hi u v iu iv
      by_cases d : i ∈ D
      · exact (fixed _ (on_support d iu)).trans (fixed _ (on_support d iv)).symm
      have a : i ∈ C ∪ F := union.symm ▸ (show i ∈ R from mem_sdiff.mpr ⟨hi,d⟩)
      rcases mem_union.mp a with c|t
      · have left : u ∉ points I F := fun z => disjoint_left.mp sep (on_support c iu) z
        have right : v ∉ points I F := fun z => disjoint_left.mp sep (on_support c iv) z
        simp only [g,if_neg left,if_neg right]
      simp only [g,if_pos (on_support t iu),if_pos (on_support t iv)]
      exact hf i t u v iu iv
    have b : p ∈ points I B := points_mono I (sdiff_subset.trans sdiff_subset) hp
    have eq := h.link g const _ b y h.right
    rw [fixed y h.road.right] at eq
    simpa only [g,if_pos hp] using eq
  have linkF : Connected I F := fun f hf p hp q hq =>
    (anchored f hf p hp).trans (anchored f hf q hq).symm
  have far : F = ∅ ∨ y ∈ points I F := by
    by_cases fy : y ∈ points I F
    · exact .inr fy
    left
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨p,_,_,hp⟩ := tips_pair m i
    have pi := on_support hi ((hp p).mpr (.inl rfl))
    let f : P → Bit := fun z => if z ∈ points I F then 1 else 0
    have const : ConstantOn I F f := fun j hj u v iu iv => by
      simp only [f,if_pos (on_support hj iu),if_pos (on_support hj iv)]
    have bad := anchored f const p pi
    simp only [f,if_pos pi,if_neg fy] at bad
    exact one_ne_zero bad
  have d := disj_of_points m sep
  have flatC : ∀ p : P, degree I (C ∪ F) p = 0 ∨ degree I (C ∪ F) p = 2 :=
    fun p => by rw [union]; exact flat p
  have flatF : ∀ p : P, degree I (F ∪ C) p = 0 ∨ degree I (F ∪ C) p = 2 :=
    fun p => by rw [union_comm]; exact flatC p
  exact ⟨C,F,h,ring_piece linkC flatC d sep,ring_piece linkF flatF d.symm sep.symm,
    sep,xC,pos,far,union.symm⟩



end
end Gillibert.Harbor
end

section
/-! The cycle at the first branch and the support which remains fixed. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F : Finset E}

namespace Frame
variable (h : Frame I B D C F x y)
include h

lemma unite : B = C ∪ (D ∪ F) := by
  calc
    B = D ∪ (B \ D) := (union_sdiff_of_subset h.sub).symm
    _ = D ∪ (C ∪ F) := by rw [h.residual]
    _ = _ := union_left_comm _ _ _

lemma inside : C ⊆ B := by rw [h.unite]; exact subset_union_left

lemma outside : D ∪ F ⊆ B := by rw [h.unite]; exact subset_union_right

lemma road_free : Disjoint D (C ∪ F) := by
  rw [← h.residual]
  exact disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a

lemma disj (m : Mesh I) : Disjoint C (D ∪ F) := by
  exact disjoint_union_right.mpr
    ⟨(h.road_free.mono_right subset_union_left).symm,disj_of_points m h.sep⟩

lemma together : Same I (B \ D) x y ↔ y ∈ points I C := by
  constructor
  · intro s
    let f : P → Bit := fun p => if p ∈ points I C then 1 else 0
    have const : ConstantOn I (B \ D) f := by
      rw [h.residual]
      intro i hi u v iu iv
      rcases mem_union.mp hi with a|b
      · simp only [f,if_pos (on_support a iu),if_pos (on_support a iv)]
      have off (p : P) (ip : I p i) : p ∉ points I C :=
        fun q => disjoint_left.mp h.sep q (on_support b ip)
      simp only [f,if_neg (off u iu),if_neg (off v iv)]
    by_contra no
    have bad := s f const
    simp only [f,if_pos h.center,if_neg no] at bad
    exact one_ne_zero bad
  intro u
  exact (same_of_conn h.ring.link h.center u).mono (by rw [h.residual]; exact subset_union_left)

lemma touch (a : p ∈ points I C) (b : p ∈ points I (D ∪ F)) : p = x ∨ p = y := by
  have r := (on_union.mp b).resolve_right (fun k => disjoint_left.mp h.sep a k)
  apply h.rest.2.2.2 p r
  rw [h.residual]
  exact on_union.mpr (.inl a)

lemma from_root : x ∈ points I (D ∪ F) := on_union.mpr (.inl h.road.left)

lemma to_end : y ∈ points I (D ∪ F) := on_union.mpr (.inl h.road.right)

lemma exterior_link : Connected I (D ∪ F) := by
  rcases h.far with e|a
  · rw [e,union_empty]
    exact h.road.link
  exact join h.road.link h.other.link h.road.right a

lemma at_root (m : Mesh I) : degree I (D ∪ F) x = 1 := by
  have a := h.first
  rw [h.unite,add_degree (h.disj m),h.ring.two h.center] at a
  omega

lemma at_end (m : Mesh I) : (y ∈ points I C ∧ degree I (D ∪ F) y = 1) ∨
    (y ∉ points I C ∧ degree I (D ∪ F) y = 3) := by
  have a := h.last
  rw [h.unite,add_degree (h.disj m)] at a
  by_cases b : y ∈ points I C
  · rw [h.ring.two b] at a
    exact .inl ⟨b,by omega⟩
  rw [absent b] at a
  exact .inr ⟨b,by omega⟩

lemma exterior_flat (m : Mesh I) (px : p ≠ x) (py : p ≠ y) :
    degree I (D ∪ F) p = 0 ∨ degree I (D ∪ F) p = 2 := by
  have a := h.mid p px py
  rw [h.unite,add_degree (h.disj m)] at a
  rcases h.ring.flat p with c|c <;> omega

end Frame


end
end Gillibert.Harbor
end

section
/-! A local terminal problem for a cycle with chords and independent extra vertices. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {L : Finset E}

def terminals (I : P → E → Prop) (L : Finset E) :=
  Finset.univ.filter fun p => degree I L p = 2

omit [Fintype E] in
lemma is_terminal : p ∈ terminals I L ↔ degree I L p = 2 := by simp [terminals]

/-- The selected edges L consist of C, some chords and some three-edge stars
with their centers off C. The terminals on C are precisely the sites of L-degree two. -/
structure Socket (I : P → E → Prop) (C L : Finset E) (x : P) : Prop where
  ring : Ring I C
  sub : C ⊆ L
  off : ∀ p ∈ points I L, p ∉ points I C →
    degree I L p = 3 ∧ ∀ (i : E) (u : P), Edge I i p u → u ∈ points I C
  root : x ∈ terminals I L
  another : ∃ t ∈ terminals I L, t ≠ x

/-- A simple dominating path which keeps all terminals and has two of them as ends. -/
structure Answer (I : P → E → Prop) (L A : Finset E) (x y : P) : Prop where
  path : Stroke I A x y
  sub : A ⊆ L
  finish : y ∈ terminals I L
  keep : terminals I L ⊆ points I A
  hits : L ⊆ covered I A

def Terminal (I : P → E → Prop) : Prop :=
  ∀ C L x, Socket I C L x → ∃ A y, Answer I L A x y

omit [Fintype E] in
lemma Socket.on_ring (h : Socket I C L x) : terminals I L ⊆ points I C := by
  intro p hp
  have two := is_terminal.mp hp
  by_contra no
  have bad := (h.off p (positive.mpr (by omega)) no).1
  omega

lemma Socket.terminal_of_gap (h : Socket I C L x) (m : Mesh I)
    (a : p ∈ points I C) (i : I p e) (n : e ∉ L) : p ∈ terminals I L := by
  have d := h.ring.two a
  have s := degree_mono I h.sub p
  have lt : degree I L p ≠ 3 := fun t => n (full_edge m t i)
  have := cap m L p
  exact is_terminal.mpr (by omega)



end
end Gillibert.Harbor
end

section
/-! The selected ring consists of a cycle with all unreserved chords,
    together with all omitted vertices whose neighbors lie on that cycle. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F L : Finset E}

def Robust (I : P → E → Prop) : Prop :=
  ∀ U : Finset P, U.Nonempty → Uᶜ.Nonempty → 2 ≤ cost I U

def Internal (I : P → E → Prop) (B C : Finset E) (p : P) :=
  p ∉ points I B ∧ ∀ (i : E) (u : P), Edge I i p u → u ∈ points I C

def links (I : P → E → Prop) (B C A : Finset E) :=
  univ.filter (fun i => i ∉ A ∧ ∀ p : P, I p i → p ∈ points I C ∨ Internal I B C p)

lemma linked : e ∈ links I B C A ↔
    e ∉ A ∧ ∀ p : P, I p e → p ∈ points I C ∨ Internal I B C p := by simp [links]

lemma free : Disjoint (links I B C A) A :=
  disjoint_left.mpr fun _ h => (linked.mp h).1

lemma locale (a : p ∈ points I (links I B C A)) : p ∈ points I C ∨ Internal I B C p := by
  obtain ⟨i,hi,ip⟩ := witness a
  exact (linked.mp hi).2 p ip

lemma outward (m : Mesh I) (s : A ⊆ B)
    (a : p ∈ points I (links I B C A)) (n : p ∉ points I C) :
    degree I (links I B C A) p = 3 ∧ ∀ (i : E) (u : P), Edge I i p u → u ∈ points I C := by
  have q := (locale a).resolve_left n
  refine ⟨degree_of_all m ?_,q.2⟩
  intro i ip
  apply linked.mpr
  refine ⟨fun h => q.1 (on_support (s h) ip),?_⟩
  intro u iu
  by_cases pu : p = u
  · exact .inr (pu ▸ q)
  exact .inl (q.2 i u ⟨ip,iu,pu⟩)

namespace Frame
variable (h : Frame I B D C F x y)
include h

lemma active (m : Mesh I) : C ⊆ links I B C (D ∪ F) := by
  intro i hi
  exact linked.mpr ⟨disjoint_left.mp (h.disj m) hi,fun _ ip => .inl (on_support hi ip)⟩

lemma at_contact (m : Mesh I) (a : p ∈ points I C)
    (b : p ∈ points I (D ∪ F)) : p ∈ terminals I (links I B C (D ∪ F)) := by
  obtain ⟨i,hi,ip⟩ := witness b
  have n : i ∉ links I B C (D ∪ F) := fun r => (linked.mp r).1 hi
  have gap : degree I (links I B C (D ∪ F)) p ≠ 3 := fun t => n (full_edge m t ip)
  have := degree_mono I (h.active m) p
  have := h.ring.two a
  have := cap m (links I B C (D ∪ F)) p
  exact is_terminal.mpr (by omega)

lemma socket (m : Mesh I) (wide : Robust I) : Socket I C (links I B C (D ∪ F)) x := by
  let L := links I B C (D ∪ F)
  have root : x ∈ terminals I L := h.at_contact m h.center h.from_root
  refine ⟨h.ring,h.active m,fun _ => outward m h.outside,root,?_⟩
  by_cases yC : y ∈ points I C
  · exact ⟨y,h.at_contact m yC h.to_end,h.ne.symm⟩
  have yes : x ∈ points I L := points_mono I (h.active m) h.center
  have no : y ∉ points I L := fun a => ((locale a).resolve_left yC).1 h.right
  have lower := wide (points I L) ⟨x,yes⟩ ⟨y,mem_compl.mpr no⟩
  by_contra! contra
  have inc : cuts I (points I L) ⊆ part I (D ∪ F) x := by
    intro i hi
    obtain ⟨⟨p,hp,ip⟩,q,hq,iq⟩ := (crossing I).mp hi
    have away : i ∉ L := fun a => hq (on_support a iq)
    have gap : degree I L p ≠ 3 := fun t => away (full_edge m t ip)
    have pc : p ∈ points I C := (locale hp).resolve_right (fun k => by
      have n : p ∉ points I C := fun a => k.1 (points_mono I h.inside a)
      exact gap (outward m h.outside hp n).1)
    have d := h.ring.two pc
    have u : degree I C p ≤ degree I L p := degree_mono I (h.active m) p
    have v := cap m L p
    have term : p ∈ terminals I L := is_terminal.mpr (by omega)
    have eq : p = x := contra p term
    subst p
    have ib : i ∈ B := full_edge m h.first ip
    rw [h.unite] at ib
    exact mem_part.mpr ⟨(mem_union.mp ib).resolve_left (fun a => away (h.active m a)),ip⟩
  have upper : cost I (points I L) ≤ degree I (D ∪ F) x := card_le_card inc
  have := h.at_root m
  omega

lemma unreserved (m : Mesh I) (wide : Robust I)
    (t : p ∈ terminals I (links I B C (D ∪ F))) (px : p ≠ x) (py : p ≠ y) :
    ∃ i ∉ D ∪ F, i ∉ links I B C (D ∪ F) ∧ ∃ q, Edge I i p q ∧
      q ∉ points I C ∧ ¬ Internal I B C q := by
  have pc := (h.socket m wide).on_ring t
  have two := is_terminal.mp t
  obtain ⟨i,ni,ip⟩ := (full_or_gap m p (links I B C (D ∪ F))).resolve_left (by omega)
  obtain ⟨q,a⟩ := Line.other m ip
  have dis : i ∉ D ∪ F := fun w => (h.touch pc (on_support w ip)).elim px py
  have n : ¬ (q ∈ points I C ∨ Internal I B C q) := by
    intro k
    apply ni
    refine linked.mpr ⟨dis,?_⟩
    intro u iu
    rcases a.ends m iu with rfl|rfl
    · exact .inl pc
    exact k
  exact ⟨i,dis,ni,q,a,fun u => n (.inl u),fun u => n (.inr u)⟩

end Frame


end
end Gillibert.Harbor
end

section
/-! Small induced forests and the number of degree-two outlets. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {L : Finset E} {U V Z : Finset P}

/-- The uniform cut estimate supplied by vertex transitivity and girth eight. -/
def Room (I : P → E → Prop) : Prop :=
  ∀ (U : Finset P) (k : ℕ), 1 ≤ k → k ≤ 6 → k ≤ U.card → k ≤ Uᶜ.card → k + 2 ≤ cost I U

lemma Room.robust (r : Room I) : Robust I :=
  fun U a b => le_trans (by decide : 2 ≤ 1 + 2) (r U 1 le_rfl (by decide)
    (card_pos.mpr a) (card_pos.mpr b))

/-- Each cut edge uses the only vacant slot of a site of degree two. -/
lemma vacancy_unique {i j : E} (m : Mesh I) (d : degree I L p = 2)
    (a : I p i) (b : I p j) (n : i ∉ L) (q : j ∉ L) : i = j := by
  have full : degree I (insert i L) p = 3 := by rw [degree_add n,d,if_pos a]
  exact ((mem_insert.mp (full_edge m full b)).resolve_right q).symm

lemma outlets (m : Mesh I) (h : ∀ p ∈ points I L, 2 ≤ degree I L p) :
    cost I (points I L) ≤ (terminals I L).card := by
  by_cases n : ¬ Nonempty P
  · have zero : cuts I (points I L) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨p,_⟩ := ((crossing I).mp hi).1
      exact n ⟨p⟩
    simp [cost,zero]
  let _ : Nonempty P := not_not.mp n
  have slot (i : E) (hi : i ∈ cuts I (points I L)) :
      i ∉ L ∧ ∃ p ∈ terminals I L, I p i := by
    obtain ⟨⟨u,hu,iu⟩,v,hv,iv⟩ := (crossing I).mp hi
    have no : i ∉ L := fun a => hv (on_support a iv)
    have gap : degree I L u ≠ 3 := fun d => no (full_edge m d iu)
    have := cap m L u
    have := h u hu
    exact ⟨no,u,is_terminal.mpr (by omega),iu⟩
  choose f hf using fun i hi => (slot i hi).2
  apply card_le_card_of_injOn (fun i => if a : i ∈ cuts I (points I L) then f i a
      else Classical.arbitrary P)
  · intro i hi
    have hi' : i ∈ cuts I (points I L) := hi
    simp only [dif_pos hi']
    exact (hf i hi').1
  intro i hi j hj eq
  have a : i ∈ cuts I (points I L) := hi
  have b : j ∈ cuts I (points I L) := hj
  simp only [dif_pos a,dif_pos b] at eq
  exact vacancy_unique m (is_terminal.mp (hf i a).1) (hf i a).2
    (eq.symm ▸ (hf j b).2) (slot i a).1 (slot j b).1

lemma Ring.cheap (c : Ring I C) (m : Mesh I) : cost I (points I C) ≤ (points I C).card := by
  apply le_trans (outlets m (fun _ a => (c.two a).ge))
  apply card_le_card
  intro p hp
  exact positive.mpr (by rw [is_terminal.mp hp]; decide)

lemma Ring.lower (c : Ring I C) (m : Mesh I) (r : Room I)
    (ne : (points I C).Nonempty) (avoid : Disjoint (points I C) Z) :
    min 6 Z.card ≤ (points I C).card := by
  by_contra! less
  have sub : Z ⊆ (points I C)ᶜ := fun _ h => mem_compl.mpr (fun k => disjoint_left.mp avoid k h)
  have := card_le_card sub
  have := r (points I C) (points I C).card (card_pos.mpr ne) (by omega) le_rfl (by omega)
  have := c.cheap m
  omega

lemma Socket.price (s : Socket I C L x) (m : Mesh I) :
    cost I (points I L) ≤ (terminals I L).card := by
  apply outlets m
  intro p hp
  by_cases a : p ∈ points I C
  · exact (s.ring.two a).ge.trans (degree_mono I s.sub p)
  rw [(s.off p hp a).1]
  decide

lemma Socket.large (s : Socket I C L x) (m : Mesh I) (r : Room I)
    (big : 6 ≤ (points I L)ᶜ.card) : 8 ≤ (terminals I L).card := by
  have sub := points_mono I s.sub
  have d : Disjoint (points I C) (points I L)ᶜ :=
    disjoint_left.mpr fun _ a b => mem_compl.mp b (sub a)
  have low := s.ring.lower m r ⟨_,s.on_ring s.root⟩ d
  have := card_le_card sub
  exact (r _ 6 (by decide) le_rfl (by omega) big).trans (s.price m)

lemma split_price (r : Room I) (s : U ⊆ Z) (l : 2 ≤ U.card)
    (t : 2 ≤ (Z \ U).card) (q : 2 ≤ Zᶜ.card)
    (no : ∀ i p, p ∈ U → I p i → ∀ u ∈ Z \ U, ¬ I u i) :
    8 ≤ cost I Z := by
  have left := r U 2 (by decide) (by decide) l (q.trans (card_le_card
    (show Zᶜ ⊆ Uᶜ from fun _ h => mem_compl.mpr fun u => mem_compl.mp h (s u))))
  have right := r (Z \ U) 2 (by decide) (by decide) t (q.trans (card_le_card
    (show Zᶜ ⊆ (Z \ U)ᶜ from fun _ h => mem_compl.mpr fun u => mem_compl.mp h (mem_sdiff.mp u).1)))
  have dis : Disjoint (cuts I U) (cuts I (Z \ U)) := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨p,hp,ip⟩ := ((crossing I).mp a).1
    obtain ⟨u,hu,iu⟩ := ((crossing I).mp b).1
    exact no i p hp ip u hu iu
  have sub : cuts I U ∪ cuts I (Z \ U) ⊆ cuts I Z := by
    intro i hi
    rcases mem_union.mp hi with a|b
    · obtain ⟨⟨p,hp,ip⟩,u,hu,iu⟩ := (crossing I).mp a
      exact (crossing I).mpr ⟨⟨p,s hp,ip⟩,u,fun z =>
        no i p hp ip u (mem_sdiff.mpr ⟨z,hu⟩) iu,iu⟩
    obtain ⟨⟨p,hp,ip⟩,u,hu,iu⟩ := (crossing I).mp b
    refine (crossing I).mpr ⟨⟨p,(mem_sdiff.mp hp).1,ip⟩,u,?_,iu⟩
    intro z
    have ux : u ∈ U := by
      by_contra n
      exact hu (mem_sdiff.mpr ⟨z,n⟩)
    exact no i u ux iu p hp ip
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  exact le_trans (Nat.add_le_add left right) le



end
end Gillibert.Harbor
end

section
/-! Small induced sets on the shorter side of a cut have no cycles. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {U Z : Finset P} {i j : E} {a b : P}

def Thin (I : P → E → Prop) (Z : Finset P) :=
  ∀ U ⊆ Z, U.Nonempty → (inside I U).card < U.card

lemma Room.thin (r : Room I) (m : Mesh I) (small : Z.card ≤ 6)
    (low : Z.card ≤ Zᶜ.card) : Thin I Z := by
  intro U sub ne
  have up := card_le_card sub
  have ge := card_le_card (show Zᶜ ⊆ Uᶜ from
    fun _ h => mem_compl.mpr fun k => mem_compl.mp h (sub k))
  have := metric I m U
  have := r U U.card (card_pos.mpr ne) (by omega) le_rfl (by omega)
  omega

lemma interior (m : Mesh I) (h : Edge I i x y) (a : x ∈ U) (b : y ∈ U) : i ∈ inside I U := by
  apply (mem_inside I).mpr
  intro p hp
  rcases h.ends m hp with rfl|rfl <;> assumption

lemma Thin.unique (t : Thin I Z) (m : Mesh I) (h : Edge I i x y) (k : Edge I j x y)
    (a : x ∈ Z) (b : y ∈ Z) : i = j := by
  let U : Finset P := {x,y}
  have sub : U ⊆ Z := insert_subset a (singleton_subset_iff.mpr b)
  have u : x ∈ U := by simp [U]
  have v : y ∈ U := by simp [U]
  have bound := t U sub ⟨x,u⟩
  have size : U.card = 2 := by simp [U,h.ne]
  by_contra no
  have both : ({i,j} : Finset E) ⊆ inside I U :=
    insert_subset (interior m h u v) (singleton_subset_iff.mpr (interior m k u v))
  have low := card_le_card both
  rw [card_pair no] at low
  omega

/-- Two distinct edges from a site into a small forest of at most three sites
    exhaust the forest and use all its sites. -/
lemma Thin.exhaust (t : Thin I Z) (m : Mesh I) (small : Z.card ≤ 3) (ij : i ≠ j)
    (h : Edge I i p a) (k : Edge I j p b) (u : p ∈ Z) (v : a ∈ Z) (w : b ∈ Z) :
    a ≠ b ∧ Z = {p,a,b} ∧ inside I Z = {i,j} := by
  have n : a ≠ b := fun eq => ij (t.unique m h (eq.symm ▸ k) u v)
  have bound := t Z Subset.rfl ⟨_,u⟩
  have sites : ({p,a,b} : Finset P) ⊆ Z := insert_subset u (insert_subset v (singleton_subset_iff.mpr w))
  have edges : ({i,j} : Finset E) ⊆ inside I Z :=
    insert_subset (interior m h u v) (singleton_subset_iff.mpr (interior m k u w))
  refine ⟨n,(eq_of_subset_of_card_le sites ?_).symm,(eq_of_subset_of_card_le edges ?_).symm⟩
  · simpa [h.ne,k.ne,n] using small
  rw [card_pair ij]
  omega



end
end Gillibert.Harbor
end

section
/-! Replacing the first cycle by a terminal path preserves the covered labels. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F L : Finset E} {t : P}

/-- One branch and one leaf after the replacement. -/
structure Half (I : P → E → Prop) (A : Finset E) (y t : P) : Prop extends Best I A where
  ne : y ≠ t
  tip : degree I A t = 1
  trunk : degree I A y = 3
  mid : ∀ p, p ≠ y → p ≠ t → degree I A p = 0 ∨ degree I A p = 2

omit [Fintype E] in
lemma odd_le (mid : ∀ p, p ≠ y → p ≠ t → degree I A p = 0 ∨ degree I A p = 2) :
    odd I A ⊆ {y,t} := by
  intro p hp
  have d : degree I A p % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hp)
  by_cases py : p = y
  · exact mem_insert.mpr (.inl py)
  by_cases pt : p = t
  · exact mem_insert.mpr (.inr (mem_singleton.mpr pt))
  rcases mid p py pt <;> omega

namespace Frame
variable (h : Frame I B D C F x y)
variable (a : Answer I (links I B C (D ∪ F)) A x t)
include h a

lemma keep_end (m : Mesh I) (u : y ∈ points I C) : y ∈ points I A :=
  a.keep (h.at_contact m u h.to_end)

lemma preserved (m : Mesh I) (wide : Robust I) :
    covered I B ⊆ covered I (A ∪ (D ∪ F)) := by
  intro i hi
  obtain ⟨p,hp,ip⟩ := seen.mp hi
  rw [h.unite] at hp
  rcases on_union.mp hp with c|b
  · by_cases s : i ∈ links I B C (D ∪ F)
    · exact covered_mono _ subset_union_left (a.hits s)
    have term := (h.socket m wide).terminal_of_gap m c ip s
    exact seen.mpr ⟨p,on_union.mpr (.inl (a.keep term)),ip⟩
  exact seen.mpr ⟨p,on_union.mpr (.inr b),ip⟩

lemma turning (m : Mesh I) (conn : Conn I) (wide : Robust I) :
    Half I (A ∪ (D ∪ F)) y t ∧ covered I (A ∪ (D ∪ F)) = covered I B := by
  have dis : Disjoint A (D ∪ F) := free.mono_left a.sub
  have joinA := join a.path.link h.exterior_link a.path.left h.from_root
  have mid (p : P) (py : p ≠ y) (pt : p ≠ t) :
      degree I (A ∪ (D ∪ F)) p = 0 ∨ degree I (A ∪ (D ∪ F)) p = 2 := by
    have d := add_degree (I:=I) dis p
    by_cases px : p = x
    · subst p
      rw [a.path.first,h.at_root m] at d
      exact .inr d
    have := cap m (A ∪ (D ∪ F)) p
    have := h.exterior_flat m px py
    have := a.path.mid p px pt
    omega
  have low := card_le_card (odd_le mid)
  have small : (odd I (A ∪ (D ∪ F))).card ≤ 2 :=
    low.trans ((card_insert_le _ _).trans (by simp))
  obtain ⟨best,eq⟩ := h.toBest.shift joinA small (h.preserved a m wide)
  have n : y ≠ t := by
    intro same
    have size := best.two m conn
    rw [size] at low
    simp [same] at low
  refine ⟨⟨best,n,?_,?_,mid⟩,eq⟩
  · have tc := (h.socket m wide).on_ring a.finish
    have no : t ∉ points I (D ∪ F) := fun r => (h.touch tc r).elim a.path.ne.symm n.symm
    rw [add_degree dis,a.path.last,absent no]
  have d := add_degree (I:=I) dis y
  have bound := cap m (A ∪ (D ∪ F)) y
  rcases h.at_end m with ⟨yc,b⟩|⟨_,b⟩
  · have := a.path.two (h.keep_end a m yc) h.ne.symm n
    omega
  omega

end Frame

lemma Half.step (h : Half I A y t) (m : Mesh I) (a : Edge I e t z) (n : e ∉ A) :
    covered I (insert e A) = covered I A ∧
    ((z ∈ points I A ∧ Profile I (insert e A) y z) ∨
      (z ∉ points I A ∧ Half I (insert e A) y z)) := by
  obtain ⟨best,eq⟩ := h.toBest.add m a.left n (odd_one h.tip)
  have yz : y ≠ z := fun u => n (full_edge m h.trunk (u.symm ▸ a.right))
  have trunk : degree I (insert e A) y = 3 := by
    have v := cap m (insert e A) y
    have d := degree_add (I:=I) n y
    rw [h.trunk] at d
    omega
  have mid (p : P) (py : p ≠ y) (pz : p ≠ z) :
      degree I (insert e A) p = 0 ∨ degree I (insert e A) p = 2 := by
    rw [degree_add n]
    by_cases pt : p = t
    · rw [pt,h.tip,if_pos a.left]
      exact .inr rfl
    rw [if_neg (fun i => (a.ends m i).elim pt pz),add_zero]
    exact h.mid p py pt
  have d := degree_add (I:=I) n z
  rw [if_pos a.right] at d
  refine ⟨eq,?_⟩
  by_cases p : z ∈ points I A
  · have l := positive.mp p
    have := h.mid z yz.symm a.ne.symm
    exact .inl ⟨p,best,yz,trunk,by omega,mid⟩
  rw [absent p] at d
  exact .inr ⟨p,best,yz,d,trunk,mid⟩




end
end Gillibert.Harbor
end

section
/-! Edges near the branches of a maximum theta cannot reach uncovered labels. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F : Finset E}

def dark (I : P → E → Prop) (B : Finset E) :=
  Finset.univ.filter fun p => ∃ e ∉ covered I B, I p e

lemma in_dark : x ∈ dark I B ↔ ∃ e ∉ covered I B, I x e := by simp [dark]

lemma lit (h : x ∈ points I B) : x ∉ dark I B := by
  intro d
  obtain ⟨i,no,ix⟩ := in_dark.mp d
  exact no (seen.mpr ⟨x,h,ix⟩)

lemma Best.stop (h : Best I B) (m : Mesh I) (v : x ∈ odd I B) (a : Edge I e x y) :
    y ∉ dark I B := by
  by_cases b : e ∈ B
  · exact lit (on_support b a.right)
  have w := lit (on_support (B:=insert e B) (mem_insert_self _ _) a.right)
  simpa only [dark,(h.add m a.left b v).2] using w

lemma Best.remove (h : Best I B) (m : Mesh I) (a : Edge I e x y)
    (b : e ∈ B) (v : x ∈ odd I B) (l : Connected I (B.erase e))
    (s : covered I B ⊆ covered I (B.erase e)) :
    Best I (B.erase e) ∧ covered I (B.erase e) = covered I B := by
  refine h.shift l ?_ s
  have sub : odd I (B.erase e) ⊆ insert y ((odd I B).erase x) := by
    intro p hp
    by_cases q : p = y
    · exact mem_insert.mpr (.inl q)
    have t : degree I (B.erase e) p % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hp)
    have eq := degree_erase (I:=I) b p
    have px : p ≠ x := by
      intro r
      subst p
      have u : degree I B x % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp v)
      rw [if_pos a.left] at eq
      omega
    rw [if_neg (fun i => (a.ends m i).elim px q),add_zero] at eq
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨px,mem_odd.mpr
      (Nat.odd_iff.mpr (by change degree I B p % 2 = 1; omega))⟩))
  have r := (card_le_card sub).trans (card_insert_le _ _)
  have := card_erase_lt_of_mem v
  have := h.few
  omega

lemma Best.trim (h : Best I B) (m : Mesh I) (a : Edge I e x y) (b : e ∈ B)
    (d : degree I B x = 1) (u : degree I B y = 2)
    (all : ∀ i w, Edge I i x w → w ∈ points I B) :
    Best I (B.erase e) ∧ covered I (B.erase e) = covered I B := by
  have away (p : P) (hp : p ∈ points I B) (np : p ≠ x) : p ∈ points I (B.erase e) := by
    by_cases pe : I p e
    · have py := (a.ends m pe).resolve_left np
      exact py ▸ erase_points u.ge b
    exact keep_points hp pe
  apply h.remove m a b (odd_one d)
  · intro f hf p hp q hq
    let g : P → Bit := fun u => if u = x then f y else f u
    have unchanged (u : P) (hu : u ∈ points I (B.erase e)) : g u = f u := by
      refine if_neg ?_
      intro eq
      subst u
      have := positive.mp hu
      rw [empty_at_leaf d b a.left] at this
      omega
    have const : ConstantOn I B g := by
      intro i hi u v iu iv
      by_cases ie : i = e
      · subst i
        rcases a.ends m iu with rfl|rfl <;> rcases a.ends m iv with rfl|rfl <;> simp [g]
      have k := mem_erase.mpr ⟨ie,hi⟩
      rw [unchanged u (on_support k iu),unchanged v (on_support k iv)]
      exact hf _ k _ _ iu iv
    rw [← unchanged p hp, ← unchanged q hq]
    exact h.link g const _ (points_mono I (erase_subset _ _) hp) _
      (points_mono I (erase_subset _ _) hq)
  intro i hi
  obtain ⟨p,hp,ip⟩ := seen.mp hi
  by_cases px : p = x
  · subst p
    obtain ⟨w,iw⟩ := Line.other m ip
    exact seen.mpr ⟨w,away _ (all i w iw) iw.ne.symm,iw.right⟩
  exact seen.mpr ⟨p,away p hp px,ip⟩

lemma Profile.safe (h : Profile I B x y) (m : Mesh I) (b : e ∈ B)
    (s : Same I (B.erase e) x y) : OnCycle I B e := by
  intro f hf u v iu iv
  have pair : odd I B = {x,y} := by
    apply Subset.antisymm (odd_le h.mid)
    intro w hw
    rcases mem_insert.mp hw with a|a
    · exact a.symm ▸ odd_three h.first
    exact (mem_singleton.mp a).symm ▸ odd_three h.last
  let value := fun i : E => ∑ p, (if I p i then f p else 0)
  have vanish (i : E) (hi : i ∈ B.erase e) : value i = 0 := by
    obtain ⟨z,w,n,eq⟩ := tips_pair m i
    have same := hf i hi z w ((eq z).mpr (.inl rfl)) ((eq w).mpr (.inr rfl))
    exact (two_sum _ z w n.symm eq f).trans (by rw [same,bit_add])
  have zero : ∑ i ∈ B, value i = 0 := by
    apply (Gillibert.Line.total m B f).trans
    rw [pair,sum_insert (by simpa using h.ne),sum_singleton,s f hf,bit_add]
  rw [← add_sum_erase _ _ b,sum_eq_zero vanish,add_zero] at zero
  by_cases eq : u = v
  · rw [eq]
  have ends : ∀ w, I w e ↔ w = u ∨ w = v := by
    intro w
    exact ⟨fun i => (Edge.mk iu iv eq).ends m i,by rintro (rfl|rfl) <;> assumption⟩
  have two := two_sum _ u v (Ne.symm eq) ends f
  exact add_left_cancel ((bit_add (f u)).trans (two.symm.trans zero).symm)

lemma Profile.open_edge (h : Profile I B x y) (m : Mesh I)
    (a : Edge I e z p) (b : e ∈ B) (v : z ∈ odd I B)
    (s : Same I (B.erase e) x y) :
    Best I (B.erase e) ∧ covered I (B.erase e) = covered I B ∧ points I B ⊆ points I (B.erase e) := by
  have safe := h.safe m b s
  have own := safe.support m
  have link : Connected I (B.erase e) := by
    intro f hf u hu w hw
    exact h.link f (safe.across f hf) _ (points_mono I (erase_subset _ _) hu)
      _ (points_mono I (erase_subset _ _) hw)
  have sub : covered I B ⊆ covered I (B.erase e) := by
    intro i hi
    obtain ⟨u,hu,iu⟩ := seen.mp hi
    exact seen.mpr ⟨u,own hu,iu⟩
  obtain ⟨g,t⟩ := h.toBest.remove m a b v link sub
  exact ⟨g,t,own⟩




end
end Gillibert.Harbor
end

section
/-! Local consequences of optimal coverage when both branches lie on the ring. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F : Finset E} {t w : P} {i j : E}

omit [Fintype E] in
lemma Ring.closed (c : Ring I C) : odd I C = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  have d : degree I C p % 2 = 1 := Nat.odd_iff.mp (mem_odd.mp hp)
  rcases c.flat p <;> omega

lemma Best.two_dark (h : Best I B) (m : Mesh I) : 2 ≤ (dark I B).card := by
  obtain ⟨i,no⟩ : ∃ i, i ∉ covered I B := by
    by_contra! h'
    exact h.miss (eq_univ_of_forall h')
  have sub : tips I i ⊆ dark I B :=
    fun p a => in_dark.mpr ⟨i,no,(mem_tips I p i).mp a⟩
  exact le_trans (m.two i).ge (card_le_card sub)

namespace Frame
variable (h : Frame I B D C F x y)
include h

lemma clear (m : Mesh I) (r : Room I) :
    ∃ i ∈ covered I B, i ∉ covered I C := by
  by_contra! no
  have conn : Conn I := fun U a b =>
    lt_of_lt_of_le (by decide : 0 < 2) (r.robust U a b)
  have short : (odd I C).card ≤ 2 := by rw [h.ring.closed,card_empty]; decide
  exact ((h.toBest.shift h.ring.link short (fun i a => no i a)).1).not_closed m conn h.ring.closed

lemma shadow (m : Mesh I) : dark I B ⊆ (points I (links I B C (D ∪ F)))ᶜ := by
  intro p hp
  apply mem_compl.mpr
  intro ip
  rcases locale ip with pc|inside
  · exact lit (points_mono I h.inside pc) hp
  obtain ⟨i,no,pi⟩ := in_dark.mp hp
  obtain ⟨u,a⟩ := Line.other m pi
  exact no (seen.mpr ⟨u,points_mono I h.inside (inside.2 i u a),a.right⟩)

omit h in
lemma nonlocal (b : p ∈ points I B) (n : p ∉ points I C) :
    p ∈ (points I (links I B C (D ∪ F)))ᶜ :=
  mem_compl.mpr fun k => ((locale k).resolve_left n).1 b

lemma second_branch (m : Mesh I) (r : Room I)
    (small : (points I (links I B C (D ∪ F)))ᶜ.card ≤ 5)
    (many : (points I (links I B C (D ∪ F)))ᶜ.card ≤ (points I C).card) :
    y ∈ points I C := by
  by_contra n
  have yf := h.place.resolve_left n
  have sub : points I F ⊆ (points I (links I B C (D ∪ F)))ᶜ := by
    intro p hp
    exact nonlocal (points_mono I h.outside (on_union.mpr (.inr hp)))
      (fun a => disjoint_left.mp h.sep a hp)
  have big := card_le_card sub
  have cheap := h.other.cheap m
  have z : points I C ⊆ (points I F)ᶜ := fun _ a => mem_compl.mpr (disjoint_left.mp h.sep a)
  have := card_le_card z
  have := r (points I F) (points I F).card (card_pos.mpr ⟨_,yf⟩) (by omega) le_rfl (by omega)
  omega

lemma outer_degree (yc : y ∈ points I C) (pb : p ∈ points I B) (pc : p ∉ points I C) :
    degree I B p = 2 := by
  have px : p ≠ x := fun a => pc (a.symm ▸ h.center)
  have py : p ≠ y := fun a => pc (a.symm ▸ yc)
  exact (h.mid p px py).resolve_left (Nat.ne_of_gt (positive.mp pb))

lemma expose (m : Mesh I) (yc : y ∈ points I C) (a : Edge I e z p)
    (b : e ∈ B) (zc : z ∈ points I C) (pc : p ∉ points I C) :
    Best I (B.erase e) ∧ covered I (B.erase e) = covered I B ∧
      points I B ⊆ points I (B.erase e) ∧ degree I (B.erase e) p = 1 := by
  have off : e ∉ C := fun k => pc (on_support k a.right)
  have out : e ∈ D ∪ F := (mem_union.mp (h.unite ▸ b)).resolve_left off
  have oddz : z ∈ odd I B := by
    rcases h.touch zc (on_support out a.left) with rfl|rfl
    · exact odd_three h.first
    exact odd_three h.last
  have sub : C ⊆ B.erase e := fun _ k =>
    mem_erase.mpr ⟨fun eq => off (eq ▸ k),h.inside k⟩
  have same := (same_of_conn h.ring.link h.center yc).mono sub
  obtain ⟨g,eq,s⟩ := h.open_edge m a b oddz same
  have d := degree_erase (I:=I) b p
  rw [h.outer_degree yc (on_support b a.right) pc,if_pos a.right] at d
  exact ⟨g,eq,s,by omega⟩

lemma shield (m : Mesh I) (yc : y ∈ points I C) (a : Edge I e z p)
    (b : e ∈ B) (zc : z ∈ points I C) (pc : p ∉ points I C) (d : Edge I i p w) :
    w ∉ dark I B := by
  obtain ⟨g,eq,_,v⟩ := h.expose m yc a b zc pc
  simpa only [dark,eq] using g.stop m (odd_one v) d

lemma deep_shield (m : Mesh I) (yc : y ∈ points I C) (a : Edge I e z p)
    (b : e ∈ B) (zc : z ∈ points I C) (pc : p ∉ points I C)
    (g : Edge I j p t) (bj : j ∈ B) (tc : t ∉ points I C)
    (all : ∀ i w, Edge I i p w → w ∈ points I B) (d : Edge I i t w) :
    w ∉ dark I B := by
  obtain ⟨opt,eq,s,v⟩ := h.expose m yc a b zc pc
  have te : ¬ I t e := fun u => (a.ends m u).elim (fun k => tc (k.symm ▸ zc)) g.ne.symm
  have jt : j ∈ B.erase e := mem_erase.mpr ⟨fun k => te (k ▸ g.right),bj⟩
  have dt := degree_erase (I:=I) b t
  rw [h.outer_degree yc (on_support bj g.right) tc,if_neg te,add_zero] at dt
  obtain ⟨new,eq'⟩ := opt.trim m g jt v dt.symm (fun k u f => s (all k u f))
  have leaf := degree_erase (I:=I) jt t
  rw [← dt,if_pos g.right] at leaf
  have one : degree I ((B.erase e).erase j) t = 1 := by omega
  simpa only [dark,eq',eq] using new.stop m (odd_one one) d

end Frame


end
end Gillibert.Harbor
end

section
/-! A small exterior has no internal edge from a covered site
    to a site touching an uncovered edge. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F L : Finset E} {Z : Finset P} {i j : E} {w : P}

def Exit (I : P → E → Prop) (B L : Finset E) :=
  (points I L)ᶜ \ dark I B

lemma in_exit : p ∈ Exit I B L ↔ p ∉ points I L ∧ p ∉ dark I B :=
  mem_sdiff.trans (and_congr_left' mem_compl)

omit [Fintype P] [Fintype E] in
lemma two_incident (u : degree I B p = 2) :
    ∃ i j, i ≠ j ∧ i ∈ B ∧ j ∈ B ∧ I p i ∧ I p j := by
  obtain ⟨i,j,n,eq⟩ := card_eq_two.mp u
  have a : i ∈ part I B p := by simp [eq]
  have b : j ∈ part I B p := by simp [eq]
  exact ⟨i,j,n,(mem_part.mp a).1,(mem_part.mp b).1,(mem_part.mp a).2,(mem_part.mp b).2⟩

namespace Frame
variable (h : Frame I B D C F x y)
variable (named : L = links I B C (D ∪ F))

include h named in
lemma wall_at (m : Mesh I) (yc : y ∈ points I C)
    (thin : Thin I (Exit I B L)) (small : (Exit I B L).card ≤ 3)
    (pw : Edge I e p w) (wd : w ∈ dark I B) (pv : p ∈ Exit I B L) : False := by
  have mark (u : P) (a : u ∈ points I B) (n : u ∉ points I C) : u ∈ Exit I B L := by
    refine in_exit.mpr ⟨?_,lit a⟩
    rw [named]
    exact mem_compl.mp (nonlocal a n)
  have pl : p ∉ points I L := (in_exit.mp pv).1
  have pc : p ∉ points I C := by
    rw [named] at pl
    exact fun k => pl (points_mono I (h.active m) k)
  have hit : e ∈ covered I B := by
    by_contra n
    exact (in_exit.mp pv).2 (in_dark.mpr ⟨e,n,pw.left⟩)
  obtain ⟨q,hq,iq⟩ := seen.mp hit
  have qp := (pw.ends m iq).resolve_right (fun k => lit (k ▸ hq) wd)
  have pb : p ∈ points I B := qp ▸ hq
  have step (i : E) (u : P) (hi : i ∈ B) (f : Edge I i p u) : u ∈ Exit I B L := by
    apply mark u (on_support hi f.right)
    intro c
    exact h.shield m yc f.symm hi c pc pw wd
  obtain ⟨i,j,ne,hi,hj,ip,jp⟩ := two_incident (h.outer_degree yc pb pc)
  obtain ⟨a,pa⟩ := Line.other m ip
  obtain ⟨b,pg⟩ := Line.other m jp
  have av := step i a hi pa
  have bv := step j b hj pg
  obtain ⟨ab,all,used⟩ := thin.exhaust m small ne pa pg pv av bv
  have covered_all : Exit I B L ⊆ points I B := by
    rw [all]
    exact insert_subset pb (insert_subset (on_support hi pa.right)
      (singleton_subset_iff.mpr (on_support hj pg.right)))
  have ac : a ∉ points I C := by
    have out := (in_exit.mp av).1
    rw [named] at out
    exact fun k => out (points_mono I (h.active m) k)
  obtain ⟨k,hk,ka,ki⟩ : ∃ k ∈ B, I a k ∧ k ≠ i := by
    obtain ⟨d,f,n,r,s,u,v⟩ := two_incident (h.outer_degree yc (on_support hi pa.right) ac)
    by_cases q : d = i
    · exact ⟨f,s,v,fun eq => n (q.trans eq.symm)⟩
    exact ⟨d,r,u,q⟩
  obtain ⟨z,az⟩ := Line.other m ka
  have zc : z ∈ points I C := by
    by_contra no
    have im := interior m az av (mark z (on_support hk az.right) no)
    rw [used] at im
    have kj := mem_singleton.mp ((mem_insert.mp im).resolve_left ki)
    exact (pg.ends m (kj ▸ ka)).elim pa.ne.symm ab
  have all_live (f : E) (t : P) (g : Edge I f a t) : t ∈ points I B := by
    by_contra n
    have tl : t ∉ points I L := by
      rw [named]
      intro u
      exact (locale u).elim (fun k => n (points_mono I h.inside k))
        (fun k => ac (k.2 f a g.symm))
    have nt := h.shield m yc az.symm hk zc ac g
    exact n (covered_all (in_exit.mpr ⟨tl,nt⟩))
  exact h.deep_shield m yc az.symm hk zc ac pa.symm hi pc all_live pw wd

include h named in
lemma two_exits (m : Mesh I) (r : Room I)
    (no : ∀ i p, p ∈ dark I B → I p i → ∀ u ∈ Exit I B L, ¬ I u i) :
    2 ≤ (Exit I B L).card := by
  obtain ⟨i,hi,nt⟩ := h.clear m r
  obtain ⟨p,hp,ip⟩ := seen.mp hi
  obtain ⟨u,pu⟩ := Line.other m ip
  have away (w : P) (iw : I w i) : w ∉ points I L := by
    rw [named]
    intro a
    rcases locale a with c|v
    · exact nt (seen.mpr ⟨w,c,iw⟩)
    obtain ⟨z,wz⟩ := Line.other m iw
    exact nt (seen.mpr ⟨z,v.2 i z wz,wz.right⟩)
  have a : p ∈ Exit I B L := in_exit.mpr ⟨away _ ip,lit hp⟩
  have b : u ∈ Exit I B L := in_exit.mpr
    ⟨away _ pu.right,fun n => no i u n pu.right p a ip⟩
  have sub : ({p,u} : Finset P) ⊆ Exit I B L :=
    insert_subset a (singleton_subset_iff.mpr b)
  exact (card_pair pu.ne).ge.trans (card_le_card sub)

end Frame



end
end Gillibert.Harbor
end

section
/-! Following a contact out of the selected ring reaches the old exterior support.
    A contact through a skipped vertex requires one additional edge. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F H K : Finset E} {t w : P}

structure Advance (I : P → E → Prop) (C K H : Finset E) (x y w : P) : Prop
    extends Profile I H y w where
  fixed : K ⊆ H
  contact : w ∈ points I K
  away : w ∉ points I C
  tie : Same I (H \ K) x w
  close : y ∈ points I C → Same I (H \ K) y w

namespace Frame
variable (h : Frame I B D C F x y)
variable (a : Answer I (links I B C (D ∪ F)) A x t)
include h a

lemma reach (m : Mesh I) (new : Profile I H y w) (keep : A ∪ (D ∪ F) ⊆ H)
    (inK : w ∈ points I (D ∪ F)) (outC : w ∉ points I C)
    (go : Same I (H \ (D ∪ F)) t w) : Advance I C (D ∪ F) H x y w := by
  have sub : A ⊆ H \ (D ∪ F) := by
    intro i hi
    exact mem_sdiff.mpr ⟨keep (mem_union_left _ hi),(linked.mp (a.sub hi)).1⟩
  refine ⟨new,subset_union_right.trans keep,inK,outC,(a.path.same.mono sub).trans go,?_⟩
  intro yc
  exact ((same_of_conn a.path.link (h.keep_end a m yc) a.path.right).mono sub).trans go

lemma advance (m : Mesh I) (conn : Conn I) (wide : Robust I) :
    ∃ H w, Advance I C (D ∪ F) H x y w := by
  let R := A ∪ (D ∪ F)
  obtain ⟨half,eq⟩ := h.turning a m conn wide
  obtain ⟨i,no,off,q,b,qC,notIn⟩ := h.unreserved m wide a.finish a.path.ne.symm half.ne.symm
  have ni : i ∉ R := fun k => (mem_union.mp k).elim (fun u => off (a.sub u)) no
  obtain ⟨eq',next⟩ := half.step m b ni
  have first : Same I (insert i R \ (D ∪ F)) t q :=
    .edge (mem_sdiff.mpr ⟨mem_insert_self _ _,no⟩) b.left b.right
  rcases next with ⟨live,new⟩|⟨dead,more⟩
  · have inK := (on_union.mp live).resolve_left (fun u =>
      notIn ((locale (points_mono I a.sub u)).resolve_left qC))
    exact ⟨_,q,h.reach a m new (subset_insert _ _) inK qC first⟩
  have qB : q ∉ points I B := by
    intro k
    rw [h.unite] at k
    exact dead (on_union.mpr (.inr ((on_union.mp k).resolve_left qC)))
  obtain ⟨j,w,c,wC⟩ : ∃ j w, Edge I j q w ∧ w ∉ points I C := by
    by_contra! no
    exact notIn ⟨qB,no⟩
  have tc := (h.socket m wide).on_ring a.finish
  have ji : j ≠ i := by
    intro z
    subst j
    have wt := (b.ends m c.right).resolve_right c.ne.symm
    exact wC (wt.symm ▸ tc)
  have old : j ∉ R := fun u => dead (on_support u c.left)
  have nj : j ∉ insert i R := fun u => (mem_insert.mp u).elim ji old
  have hit : j ∈ covered I B := by
    rw [← eq,← eq']
    exact seen.mpr ⟨q,on_support (mem_insert_self _ _) b.right,c.left⟩
  obtain ⟨u,hu,iu⟩ := seen.mp hit
  have uw := (c.ends m iu).resolve_left (fun z => qB (z ▸ hu))
  have inK : w ∈ points I (D ∪ F) := by
    have wb : w ∈ points I B := uw ▸ hu
    rw [h.unite] at wb
    exact (on_union.mp wb).resolve_left wC
  have live : w ∈ points I (insert i R) :=
    points_mono I (subset_insert _ _) (on_union.mpr (.inr inK))
  have new := ((more.step m c nj).2.resolve_right (fun k => k.1 live)).2
  have jK : j ∉ D ∪ F := fun l => old (mem_union_right _ l)
  have second : Same I (insert j (insert i R) \ (D ∪ F)) q w :=
    .edge (mem_sdiff.mpr ⟨mem_insert_self _ _,jK⟩) c.left c.right
  have sub : insert i R \ (D ∪ F) ⊆ insert j (insert i R) \ (D ∪ F) := by
    intro d hd
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hd).1,(mem_sdiff.mp hd).2⟩
  exact ⟨_,w,h.reach a m new ((subset_insert _ _).trans (subset_insert _ _)) inK wC
    ((first.mono sub).trans second)⟩

end Frame


end
end Gillibert.Harbor
end

section
/-! Give priority to a theta over a barbell, then minimize the length of the
    selected path between the branches. A terminal answer strictly decreases it. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F H : Finset E} {w : P}

def score (I : P → E → Prop) (B D : Finset E) (x y : P) :=
  if Same I (B \ D) x y then D.card else Fintype.card E + 1 + D.card

omit [Fintype P] in
lemma score_le (I : P → E → Prop) (B D : Finset E) (x y : P) :
    score I B D x y ≤ Fintype.card E + 1 + D.card := by
  unfold score
  split <;> omega

lemma Frame.descend (h : Frame I B D C F x y) (m : Mesh I)
    (a : Advance I C (D ∪ F) H x y w) :
    ∃ R, Candidate I H R y w ∧ score I H R y w < score I B D x y := by
  have ds : D ⊆ H := subset_union_left.trans a.fixed
  rcases on_union.mp a.contact with d|f
  · have wx : w ≠ x := fun q => a.away (q.symm ▸ h.center)
    obtain ⟨R,s,lt,p⟩ := h.road.strict m d wx a.ne.symm
    refine ⟨R,⟨a.toProfile,p,s.trans ds⟩,?_⟩
    by_cases t : Same I (B \ D) x y
    · have u : Same I (H \ R) y w := by
        apply (a.close (h.together.mp t)).mono
        intro i hi
        exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
          fun r => (mem_sdiff.mp hi).2 (mem_union_left _ (s r))⟩
      simpa only [score,if_pos t,if_pos u] using lt
    have := score_le I H R y w
    rw [show score I B D x y = Fintype.card E + 1 + D.card from if_neg t]
    omega
  have yf : y ∈ points I F := by
    rcases h.far with e|d
    · have pos := positive.mp f
      rw [e,degree_empty] at pos
      omega
    exact d
  have diff : ¬ Same I (B \ D) x y := fun u => disjoint_left.mp h.sep (h.together.mp u) yf
  have df : Disjoint D F := h.road_free.mono_right subset_union_right
  have link : Same I (H \ F) y w := by
    have r : Same I (H \ F) y x := by
      apply h.road.same.symm.mono
      intro i hi
      exact mem_sdiff.mpr ⟨ds hi,disjoint_left.mp df hi⟩
    apply r.trans
    apply a.tie.mono
    intro i hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,
      fun k => (mem_sdiff.mp hi).2 (mem_union_right _ k)⟩
  obtain ⟨R,s,p⟩ := stroke_of_same m link a.ne
  have u : Same I (H \ R) y w := by
    apply (same_of_conn h.other.link yf f).mono
    intro i hi
    exact mem_sdiff.mpr ⟨a.fixed (mem_union_right _ hi),fun k => (mem_sdiff.mp (s k)).2 hi⟩
  refine ⟨R,⟨a.toProfile,p,s.trans sdiff_subset⟩,?_⟩
  have := card_le_univ R
  rw [score,if_pos u,score,if_neg diff]
  omega

lemma exists_minimum [Nonempty E] (m : Mesh I) (conn : Conn I)
    (no : ¬ ∃ A, State I A ∧ (odd I A).card ≤ 2) :
    ∃ B D x y, Candidate I B D x y ∧
      ∀ H R z w, Candidate I H R z w → score I B D x y ≤ score I H R z w := by
  obtain ⟨B,x,y,b⟩ := exists_profile m conn no
  obtain ⟨D,s,r⟩ := stroke_of_same m (same_of_conn b.link b.left b.right) b.ne
  let T := Finset.univ.filter (fun q : Finset E × Finset E × P × P =>
    Candidate I q.1 q.2.1 q.2.2.1 q.2.2.2)
  have init : (B,D,x,y) ∈ T := mem_filter.mpr ⟨mem_univ _,b,r,s⟩
  obtain ⟨⟨A,R,z,w⟩,h,best⟩ := T.exists_min_image
    (fun q => score I q.1 q.2.1 q.2.2.1 q.2.2.2) ⟨_,init⟩
  exact ⟨A,R,z,w,(mem_filter.mp h).2,fun H M u v t =>
    best (H,M,u,v) (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

theorem small_of_terminal [Nonempty E] (m : Mesh I) (wide : Robust I) (term : Terminal I) :
    ∃ A, State I A ∧ (odd I A).card ≤ 2 := by
  have conn : Conn I := fun U a b => lt_of_lt_of_le (by decide : 0 < 2) (wide U a b)
  by_contra no
  obtain ⟨B,D,x,y,h,best⟩ := exists_minimum m conn no
  obtain ⟨C,F,frame⟩ := h.split m
  obtain ⟨A,t,a⟩ := term _ _ _ (frame.socket m wide)
  obtain ⟨H,w,z⟩ := frame.advance a m conn wide
  obtain ⟨R,p,d⟩ := frame.descend m z
  exact (not_lt_of_ge (best H R y w p)) d

theorem path_of_terminal [Nonempty E] [DecidableEq E] (m : Mesh I) (wide : Robust I)
    (term : Terminal I) (Γ : SimpleGraph E)
    (adj : ∀ p i j, I p i → I p j → i ≠ j → Γ.Adj i j) :
    ∃ (u v : E) (p : Γ.Walk u v), p.IsHamiltonian := by
  obtain ⟨A,a,b⟩ := small_of_terminal m wide term
  exact path_of_few m a b Γ adj



end
end Gillibert.Harbor
end

section
/-! Every socket in the extremal argument has at least eight terminals. -/
namespace Gillibert.Harbor
open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

variable {P E : Type} [Fintype P]
variable {I : P → E → Prop} {A B C D : Finset E}
variable {e : E} {x y z p : P}

variable [Fintype E] {F L : Finset E}

lemma Frame.eight (h : Frame I B D C F x y) (m : Mesh I) (r : Room I)
    (named : L = links I B C (D ∪ F)) : 8 ≤ (terminals I L).card := by
  let Z := (points I L)ᶜ
  have s : Socket I C L x := named.symm ▸ h.socket m r.robust
  by_cases big : 6 ≤ Z.card
  · exact s.large m r big
  have small : Z.card ≤ 5 := by omega
  have sub : points I C ⊆ points I L := points_mono I s.sub
  have dis : Disjoint (points I C) Z :=
    disjoint_left.mpr fun _ a b => mem_compl.mp b (sub a)
  have bar := h.ring.lower m r ⟨_,h.center⟩ dis
  have many : Z.card ≤ (points I C).card := by omega
  have enough : Z.card ≤ Zᶜ.card := by
    have low := many.trans (card_le_card sub)
    simpa only [Z,compl_compl] using low
  have dark_in : dark I B ⊆ Z := by
    unfold Z
    rw [named]
    exact h.shadow m
  have many_dark := h.two_dark m
  have many_out := many_dark.trans (card_le_card dark_in)
  have few : (Exit I B L).card ≤ 3 := by
    change (Z \ dark I B).card ≤ 3
    rw [card_sdiff_of_subset dark_in]
    omega
  have yc : y ∈ points I C := by
    apply h.second_branch m r
    · rw [← named]
      exact small
    rw [← named]
    exact many
  have thin : Thin I (Exit I B L) := by
    have t := r.thin m (show Z.card ≤ 6 by omega) enough
    exact fun _ a b => t _ (a.trans sdiff_subset) b
  have no (i : E) (p : P) (pd : p ∈ dark I B) (ip : I p i)
      (u : P) (hu : u ∈ Exit I B L) (iu : I u i) : False := by
    have ne : u ≠ p := fun w => (in_exit.mp hu).2 (w.symm ▸ pd)
    exact h.wall_at named m yc thin few ⟨iu,ip,ne⟩ pd hu
  have exits := h.two_exits named m r no
  have cut := split_price r dark_in many_dark exits (many_out.trans enough) no
  rw [show cost I Z = cost I (points I L) from symmetric I _] at cut
  exact cut.trans (s.price m)

def WideTerminal (I : P → E → Prop) : Prop :=
  ∀ C L x, Socket I C L x → 8 ≤ (terminals I L).card → ∃ A y, Answer I L A x y

theorem small_of_eight [Nonempty E] (m : Mesh I) (r : Room I) (term : WideTerminal I) :
    ∃ A, State I A ∧ (odd I A).card ≤ 2 := by
  have conn : Conn I := fun U a b => lt_of_lt_of_le (by decide : 0 < 2) (r.robust U a b)
  by_contra no
  obtain ⟨B,D,x,y,h,best⟩ := exists_minimum m conn no
  obtain ⟨C,F,frame⟩ := h.split m
  obtain ⟨A,t,a⟩ := term _ _ _ (frame.socket m r.robust) (frame.eight m r rfl)
  obtain ⟨H,w,z⟩ := frame.advance a m conn r.robust
  obtain ⟨R,p,d⟩ := frame.descend m z
  exact (not_lt_of_ge (best H R y w p)) d




end
end Gillibert.Harbor
end

section
namespace Gillibert.Harbor
open OMA.S_gillibert_ggraph_lovasz Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Finset
open scoped Classical
noncomputable section

theorem tag_room {G : Type} [Group G] [Fintype G] {S : Set G} [Fintype (Vertex G S)]
    (long : Long S) (conn : (gGraph G S).Connected) (girth : AtLeast (incident (S:=S)) 8) :
    Room (incident (S:=S)) := by
  intro U k a b l r
  have low : AtLeast (incident (S:=S)) (k + 2) :=
    fun x c n => le_trans (by omega : k + 2 ≤ 8) (girth x c n)
  exact tag_size long.three long.ord conn (by omega) low (by omega) (by omega)

end
end Gillibert.Harbor
end

open OMA.S_gillibert_ggraph_lovasz Gillibert Finset
open scoped Classical Pointwise

open Gillibert.Clique Gillibert.Clique.Girth Gillibert.Line Gillibert.Harbor

theorem OMA.solution : OMA.R_gillibert_ggraph_lovasz_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro G grp fin S inst
  dsimp only
  rintro J rfl
  intro three ord hc gen pair last h
  have long : Long S := by
    refine ⟨three,ord,gen,pair,?_,?_⟩
    · intro a b c ab ac bc mem
      exact last ⟨b,a,c,ab.symm,bc,ac,all_three three ab.symm bc ac,.inl mem⟩
    intro a b c ab ac bc lamp
    exact last ⟨a,b,c,ab,ac,bc,all_three three ab ac bc,.inr lamp⟩
  let _ : Nonempty (Vertex G S) := hc.nonempty
  have mesh := tagMesh three ord
  have room := tag_room long hc long.girth
  have good : WideTerminal (incident (S:=S)) := by
    intro C L r s many
    obtain ⟨A,z,finish,sub,conn,ne,fst,lst,mid,keep,hits⟩ :=
      h long.girth C L r s.ring.link s.ring.flat s.sub (fun x hx out =>
        ⟨(s.off x hx out).1,fun i y a => (s.off x hx out).2 i y ⟨a.1,a.2.1,a.2.2⟩⟩)
        s.root many
    exact ⟨A,z,⟨⟨conn,ne,fst,lst,mid⟩,sub,finish,keep,hits⟩⟩
  by_contra no
  obtain ⟨B,hB,_⟩ := saturated_obstruction mesh (tagConn three hc) _ hit_adj no
  obtain ⟨A,a,d⟩ := small_of_eight mesh room good
  have := hB.few A a
  omega

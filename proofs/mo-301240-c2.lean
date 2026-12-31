import OMAStatements.S_mo_301240_c2
open OMA.S_mo_301240_c2

namespace BV

/-- Boolean-valued names over `𝔹`. -/
inductive N (𝔹 : Type) : Type 1
  | mk (ι : Type) (f : ι → N 𝔹) (b : ι → 𝔹) : N 𝔹

namespace N
variable {𝔹 : Type}

def ι : N 𝔹 → Type | mk ι _ _ => ι
def f : (x : N 𝔹) → x.ι → N 𝔹 | mk _ f _ => f
def b : (x : N 𝔹) → x.ι → 𝔹 | mk _ _ b => b

variable [CompleteBooleanAlgebra 𝔹]

noncomputable def eqv : N 𝔹 → N 𝔹 → 𝔹
  | mk _ f b, mk _ f' b' =>
    (⨅ i, (b i ⇨ ⨆ j, b' j ⊓ eqv (f i) (f' j))) ⊓ (⨅ j, (b' j ⇨ ⨆ i, b i ⊓ eqv (f i) (f' j)))

noncomputable def mem (x y : N 𝔹) : 𝔹 := ⨆ j, y.b j ⊓ eqv x (y.f j)

theorem eqv_symm (x y : N 𝔹) : eqv x y = eqv y x := by
  induction x generalizing y with
  | mk ι f b ih =>
    cases y with
    | mk ι' f' b' =>
      simp only [eqv]
      rw [inf_comm]
      simp only [ih]

theorem eqv_def (x y : N 𝔹) :
    eqv x y = (⨅ i, (x.b i ⇨ mem (x.f i) y)) ⊓ (⨅ j, (y.b j ⇨ mem (y.f j) x)) := by
  cases x with
  | mk ι f b =>
  cases y with
  | mk ι' f' b' =>
    simp only [eqv, mem, N.b, N.f, N.ι]
    congr 1
    refine iInf_congr fun j => ?_
    congr 1
    refine iSup_congr fun i => ?_
    rw [eqv_symm]

theorem le_eqv {Γ : 𝔹} {x y : N 𝔹} (h1 : ∀ i, Γ ⊓ x.b i ≤ mem (x.f i) y)
    (h2 : ∀ j, Γ ⊓ y.b j ≤ mem (y.f j) x) : Γ ≤ eqv x y := by
  rw [eqv_def]
  exact le_inf (le_iInf fun i => le_himp_iff.2 (h1 i)) (le_iInf fun i => le_himp_iff.2 (h2 i))

theorem eqv_left (x y : N 𝔹) (i : x.ι) : eqv x y ⊓ x.b i ≤ mem (x.f i) y := by
  rw [eqv_def]
  exact le_himp_iff.1 (inf_le_left.trans (iInf_le _ i))

theorem eqv_right (x y : N 𝔹) (i : y.ι) : eqv x y ⊓ y.b i ≤ mem (y.f i) x := by
  rw [eqv_symm]; exact eqv_left y x i

@[simp] theorem eqv_refl (x : N 𝔹) : eqv x x = ⊤ := by
  induction x with
  | mk ι f b ih =>
    refine top_le_iff.1 (le_eqv ?_ ?_) <;>
    · intro i
      exact le_iSup_of_le (f := fun j => b j ⊓ eqv (f i) (f j)) i
        (le_inf inf_le_right ((ih i).symm ▸ le_top))

theorem b_le_mem (x : N 𝔹) (i : x.ι) : x.b i ≤ mem (x.f i) x :=
  le_iSup_of_le (f := fun j => x.b j ⊓ eqv (x.f i) (x.f j)) i (by simp)

theorem mem_trans_aux {a : N 𝔹} (h : ∀ y z, eqv a y ⊓ eqv y z ≤ eqv a z) (y z : N 𝔹) :
    mem a y ⊓ eqv y z ≤ mem a z := by
  unfold mem
  rw [iSup_inf_eq]
  refine iSup_le fun j => ?_
  have h1 : y.b j ⊓ eqv a (y.f j) ⊓ eqv y z ≤ eqv a (y.f j) ⊓ mem (y.f j) z :=
    le_inf (inf_le_left.trans inf_le_right)
      ((le_inf inf_le_right (inf_le_left.trans inf_le_left)).trans (eqv_left y z j))
  refine h1.trans ?_
  unfold mem
  rw [inf_iSup_eq]
  refine iSup_mono fun k => ?_
  exact le_inf (inf_le_right.trans inf_le_left)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (h _ _))

theorem eqv_trans (x y z : N 𝔹) : eqv x y ⊓ eqv y z ≤ eqv x z := by
  induction x generalizing y z with
  | mk ι f b ih =>
    refine le_eqv ?_ ?_
    · intro i
      refine le_trans ?_ (mem_trans_aux (ih i) y z)
      exact le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (eqv_left (mk ι f b) y i)) (inf_le_left.trans inf_le_right)
    · intro k
      have h1 : eqv (mk ι f b) y ⊓ eqv y z ⊓ z.b k ≤ eqv (mk ι f b) y ⊓ mem (z.f k) y :=
        le_inf (inf_le_left.trans inf_le_left)
          ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (eqv_right y z k))
      refine h1.trans ?_
      unfold mem
      rw [inf_iSup_eq]
      refine iSup_le fun j => ?_
      have h2 : eqv (mk ι f b) y ⊓ (y.b j ⊓ eqv (z.f k) (y.f j)) ≤
          mem (y.f j) (mk ι f b) ⊓ eqv (z.f k) (y.f j) :=
        le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans
          (eqv_right (mk ι f b) y j)) (inf_le_right.trans inf_le_right)
      refine h2.trans ?_
      unfold mem
      rw [iSup_inf_eq]
      refine iSup_mono fun i => le_inf (inf_le_left.trans inf_le_left) ?_
      rw [eqv_symm (z.f k) (y.f j), eqv_symm (y.f j), eqv_symm (z.f k)]
      exact (le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans (ih i _ _)

theorem mem_congr_right (a y z : N 𝔹) : mem a y ⊓ eqv y z ≤ mem a z :=
  mem_trans_aux (fun _ _ => eqv_trans _ _ _) y z

theorem mem_congr_left (a c y : N 𝔹) : mem a y ⊓ eqv a c ≤ mem c y := by
  unfold mem
  rw [iSup_inf_eq]
  refine iSup_mono fun j => le_inf (inf_le_left.trans inf_le_left) ?_
  rw [eqv_symm a c]
  exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (eqv_trans _ _ _)

/-- Extensional 𝔹-valued predicates. -/
def Ext (φ : N 𝔹 → 𝔹) : Prop := ∀ x y, φ x ⊓ eqv x y ≤ φ y

theorem ext_mem_left (y : N 𝔹) : Ext (fun x => mem x y) := fun a c => mem_congr_left a c y
theorem ext_mem_right (a : N 𝔹) : Ext (fun x => mem a x) := fun y z => mem_congr_right a y z
theorem ext_eqv_left (y : N 𝔹) : Ext (fun x => eqv x y) := fun a c => by
  show eqv a y ⊓ eqv a c ≤ eqv c y
  rw [eqv_symm a c, inf_comm]; exact eqv_trans _ _ _
theorem ext_eqv_right (y : N 𝔹) : Ext (fun x => eqv y x) := fun a c => eqv_trans _ _ _
theorem Ext.inf {φ ψ : N 𝔹 → 𝔹} (h : Ext φ) (h' : Ext ψ) : Ext (fun x => φ x ⊓ ψ x) :=
  fun x y => le_inf ((inf_le_inf_right _ inf_le_left).trans (h x y))
    ((inf_le_inf_right _ inf_le_right).trans (h' x y))
theorem Ext.compl {φ : N 𝔹 → 𝔹} (h : Ext φ) : Ext (fun x => (φ x)ᶜ) := fun x y => by
  show (φ x)ᶜ ⊓ eqv x y ≤ (φ y)ᶜ
  rw [le_compl_iff_disjoint_right, disjoint_iff_inf_le]
  have : φ y ⊓ eqv y x ≤ φ x := h y x
  calc (φ x)ᶜ ⊓ eqv x y ⊓ φ y ≤ (φ x)ᶜ ⊓ φ x := by
        refine le_inf (inf_le_left.trans inf_le_left) (le_trans ?_ this)
        rw [eqv_symm y x]; exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
    _ ≤ ⊥ := by simp
theorem Ext.himp {φ ψ : N 𝔹 → 𝔹} (h : Ext φ) (h' : Ext ψ) : Ext (fun x => φ x ⇨ ψ x) := by
  intro x y
  show (φ x ⇨ ψ x) ⊓ eqv x y ≤ (φ y ⇨ ψ y)
  rw [le_himp_iff]
  have h1 : φ y ⊓ eqv y x ≤ φ x := h y x
  rw [eqv_symm y x] at h1
  have h2 : (φ x ⇨ ψ x) ⊓ eqv x y ⊓ φ y ≤ ψ x := by
    refine le_trans (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans h1)) himp_inf_le
  exact (le_inf h2 (inf_le_left.trans inf_le_right)).trans (h' x y)
theorem Ext.iInf {α : Sort*} {φ : α → N 𝔹 → 𝔹} (h : ∀ a, Ext (φ a)) :
    Ext (fun x => ⨅ a, φ a x) := fun x y =>
  le_iInf fun a => (inf_le_inf_right _ (iInf_le _ a)).trans (h a x y)
theorem Ext.iSup {α : Sort*} {φ : α → N 𝔹 → 𝔹} (h : ∀ a, Ext (φ a)) :
    Ext (fun x => ⨆ a, φ a x) := fun x y => by
  show (⨆ a, φ a x) ⊓ eqv x y ≤ ⨆ a, φ a y
  rw [iSup_inf_eq]; exact iSup_mono fun a => h a x y

/-- Mixing: every weighted family of names with pairwise disjoint weights is glued. -/
theorem mix {I : Type} (w : I → 𝔹) (y : I → N 𝔹) (hw : ∀ i j, i ≠ j → w i ⊓ w j = ⊥) :
    ∃ x, ∀ i, w i ≤ eqv x (y i) := by
  refine ⟨mk (Σ i, (y i).ι) (fun p => (y p.1).f p.2) (fun p => w p.1 ⊓ (y p.1).b p.2), fun i => ?_⟩
  refine le_eqv ?_ ?_
  · rintro ⟨j, k⟩
    by_cases h : i = j
    · subst h
      exact (inf_le_right.trans inf_le_right).trans (b_le_mem (y i) k)
    · have : w i ⊓ (w j ⊓ (y j).b k) ≤ ⊥ := by rw [← inf_assoc, hw i j h]; simp
      exact this.trans bot_le
  · intro k
    exact b_le_mem (mk (Σ i, (y i).ι) (fun p => (y p.1).f p.2)
      (fun p => w p.1 ⊓ (y p.1).b p.2)) ⟨i, k⟩

theorem disjointify {I : Type} (c : I → 𝔹) : ∃ w : I → 𝔹, (∀ i, w i ≤ c i) ∧
    (∀ i j, i ≠ j → w i ⊓ w j = ⊥) ∧ ⨆ i, w i = ⨆ i, c i := by
  classical
  let r : I → I → Prop := WellOrderingRel
  have wf : WellFounded r := (inferInstance : IsWellFounded I r).wf
  have key : ∀ i j, r i j → c i ⊓ (c j ⊓ (⨆ k : {k // r k j}, c k.1)ᶜ) = ⊥ := by
    intro i j h
    refine le_bot_iff.1 ?_
    have : c i ≤ ⨆ k : {k // r k j}, c k.1 := le_iSup (fun k : {k // r k j} => c k.1) ⟨i, h⟩
    calc _ ≤ (⨆ k : {k // r k j}, c k.1) ⊓ (⨆ k : {k // r k j}, c k.1)ᶜ :=
          inf_le_inf this inf_le_right
      _ ≤ ⊥ := by simp
  refine ⟨fun i => c i ⊓ (⨆ k : {k // r k i}, c k.1)ᶜ, fun i => inf_le_left, ?_, ?_⟩
  · intro i j hij
    refine le_bot_iff.1 ?_
    rcases trichotomous_of r i j with h | h | h
    · exact (inf_le_inf_right _ inf_le_left).trans (key i j h).le
    · exact absurd h hij
    · rw [inf_comm]; exact (inf_le_inf_right _ inf_le_left).trans (key j i h).le
  · refine le_antisymm (iSup_mono fun i => inf_le_left) (iSup_le fun i => ?_)
    induction i using wf.induction with
    | _ i ih =>
      set s := ⨆ k : {k // r k i}, c k.1 with hs
      have h1 : s ≤ ⨆ i, c i ⊓ (⨆ k : {k // r k i}, c k.1)ᶜ := iSup_le fun k => ih k.1 k.2
      calc c i = (c i ⊓ s) ⊔ (c i ⊓ sᶜ) := by rw [← inf_sup_left]; simp
        _ ≤ _ := sup_le (inf_le_right.trans h1)
            (le_iSup (fun i => c i ⊓ (⨆ k : {k // r k i}, c k.1)ᶜ) i)

/-- Fullness (maximum principle). -/
theorem full {φ : N 𝔹 → 𝔹} (h : Ext φ) : ∃ x, φ x = ⨆ y, φ y := by
  classical
  have hx : ∀ c : Set.range φ, ∃ x, φ x = c := fun c => c.2
  choose x hx using hx
  obtain ⟨w, h1, h2, h3⟩ := disjointify (fun c : Set.range φ => (c : 𝔹))
  obtain ⟨z, hz⟩ := mix w x h2
  refine ⟨z, le_antisymm (le_iSup _ _) (iSup_le fun y => ?_)⟩
  have h4 : φ y ≤ ⨆ c : Set.range φ, (c : 𝔹) :=
    le_iSup (fun c : Set.range φ => (c : 𝔹)) ⟨φ y, y, rfl⟩
  refine h4.trans (h3 ▸ iSup_le fun c => ?_)
  refine le_trans (le_inf ?_ ?_) (h (x c) z)
  · rw [hx]; exact h1 c
  · rw [eqv_symm]; exact hz c

end N

/-- Ultrafilters on `𝔹`. -/
structure Ult (𝔹 : Type) [CompleteBooleanAlgebra 𝔹] where
  T : 𝔹 → Prop
  top : T ⊤
  bot : ¬ T ⊥
  inf : ∀ {a b}, T a → T b → T (a ⊓ b)
  mono : ∀ {a b}, a ≤ b → T a → T b
  em : ∀ a, T a ∨ T aᶜ

variable {𝔹 : Type} [CompleteBooleanAlgebra 𝔹]

open N in
theorem exists_ult {a : 𝔹} (ha : a ≠ ⊥) : ∃ U : Ult 𝔹, U.T a := by
  have hd : Disjoint ((Order.PFilter.principal a : Order.PFilter 𝔹) : Set 𝔹)
      ((Order.Ideal.principal (⊥ : 𝔹) : Order.Ideal 𝔹) : Set 𝔹) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    have h1 : a ≤ x := hx
    have h2 : x ≤ ⊥ := hx'
    exact ha (le_bot_iff.1 (h1.trans h2))
  obtain ⟨J, hJ, hI, hF⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hd
  have haJ : a ∉ J := fun h => Set.disjoint_left.1 hF (show a ∈ _ from le_refl a) h
  have hbot : (⊥ : 𝔹) ∈ J := J.bot_mem
  have htop : (⊤ : 𝔹) ∉ J := fun h => haJ (J.lower le_top h)
  refine ⟨⟨fun b => b ∉ J, htop, fun h => h hbot, ?_, fun hab h h' => h (J.lower hab h'), ?_⟩, haJ⟩
  · intro x y hx hy h
    rcases hJ.mem_or_mem h with h | h
    · exact hx h
    · exact hy h
  · intro x
    by_contra h
    push_neg at h
    exact htop (by simpa using J.sup_mem h.1 h.2)

theorem le_of_T {a b : 𝔹} (h : ∀ U : Ult 𝔹, U.T a → U.T b) : a ≤ b := by
  by_contra hab
  have : a ⊓ bᶜ ≠ ⊥ := fun h => hab (by
    have := disjoint_iff.2 h
    simpa using this.le_compl_right)
  obtain ⟨U, hU⟩ := exists_ult this
  exact U.bot (U.mono (by simp) (U.inf (h U (U.mono inf_le_left hU)) (U.mono inf_le_right hU)))

namespace Ult
open N
variable (U : Ult 𝔹)

theorem inf_iff {a b : 𝔹} : U.T (a ⊓ b) ↔ U.T a ∧ U.T b :=
  ⟨fun h => ⟨U.mono inf_le_left h, U.mono inf_le_right h⟩, fun h => U.inf h.1 h.2⟩
theorem compl_iff {a : 𝔹} : U.T aᶜ ↔ ¬ U.T a :=
  ⟨fun h h' => U.bot (U.mono (by simp) (U.inf h h')), fun h => (U.em a).resolve_left h⟩
theorem sup_iff {a b : 𝔹} : U.T (a ⊔ b) ↔ U.T a ∨ U.T b := by
  constructor
  · intro h
    by_contra h'
    push_neg at h'
    have := U.inf h (U.inf (U.compl_iff.2 h'.1) (U.compl_iff.2 h'.2))
    refine U.bot (U.mono ?_ this)
    rw [← compl_sup, inf_compl_self]
  · rintro (h | h)
    · exact U.mono le_sup_left h
    · exact U.mono le_sup_right h
theorem himp_iff {a b : 𝔹} : U.T (a ⇨ b) ↔ (U.T a → U.T b) := by
  rw [himp_eq, sup_iff, compl_iff]; tauto
theorem iSup_iff {φ : N 𝔹 → 𝔹} (h : Ext φ) : U.T (⨆ x, φ x) ↔ ∃ x, U.T (φ x) := by
  constructor
  · intro hs
    obtain ⟨x, hx⟩ := full h
    exact ⟨x, hx ▸ hs⟩
  · rintro ⟨x, hx⟩
    exact U.mono (le_iSup φ x) hx
theorem iInf_iff {φ : N 𝔹 → 𝔹} (h : Ext φ) : U.T (⨅ x, φ x) ↔ ∀ x, U.T (φ x) := by
  constructor
  · intro hs x
    exact U.mono (iInf_le φ x) hs
  · intro hx
    by_contra hc
    rw [← U.compl_iff, compl_iInf, U.iSup_iff h.compl] at hc
    obtain ⟨x, h'⟩ := hc
    exact U.compl_iff.1 h' (hx x)

def setoid : Setoid (N 𝔹) where
  r x y := U.T (eqv x y)
  iseqv := by
    refine ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩
    · rw [eqv_refl]; exact U.top
    · rw [eqv_symm]; exact h
    · exact U.mono (eqv_trans _ _ _) (U.inf h h')

/-- The two-valued model. -/
def M : Type 1 := Quotient U.setoid
def q (x : N 𝔹) : U.M := Quotient.mk U.setoid x
theorem q_surj (m : U.M) : ∃ x, U.q x = m := Quotient.exists_rep m
theorem q_eq {x y : N 𝔹} : U.q x = U.q y ↔ U.T (eqv x y) :=
  ⟨fun h => Quotient.exact (s := U.setoid) h, fun h => Quotient.sound (s := U.setoid) h⟩
def E : U.M → U.M → Prop :=
  Quotient.lift₂ (fun x y => U.T (mem x y)) (by
    intro x y x' y' h1 h2
    have h1 : U.T (eqv x x') := h1
    have h2 : U.T (eqv y y') := h2
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · exact U.mono (mem_congr_right _ _ _) (U.inf (U.mono (mem_congr_left _ _ _) (U.inf h h1)) h2)
    · rw [eqv_symm] at h1 h2
      exact U.mono (mem_congr_right _ _ _) (U.inf (U.mono (mem_congr_left _ _ _) (U.inf h h1)) h2))
theorem E_q {x y : N 𝔹} : U.E (U.q x) (U.q y) ↔ U.T (mem x y) := Iff.rfl

theorem extensionality : Extensionality U.E := by
  intro a b h
  obtain ⟨a, rfl⟩ := U.q_surj a
  obtain ⟨b, rfl⟩ := U.q_surj b
  rw [q_eq]
  have hx : U.T (⨅ x, (mem x a ⇨ mem x b) ⊓ (mem x b ⇨ mem x a)) := by
    rw [U.iInf_iff (((ext_mem_left a).himp (ext_mem_left b)).inf
      ((ext_mem_left b).himp (ext_mem_left a)))]
    intro x
    rw [inf_iff, himp_iff, himp_iff]
    exact ⟨(h (U.q x)).1, (h (U.q x)).2⟩
  refine U.mono (le_eqv (fun i => ?_) (fun i => ?_)) hx
  · exact (inf_le_inf ((iInf_le _ (a.f i)).trans inf_le_left) (b_le_mem a i)).trans himp_inf_le
  · exact (inf_le_inf ((iInf_le _ (b.f i)).trans inf_le_right) (b_le_mem b i)).trans himp_inf_le

end Ult

/-! ### Names for basic sets -/
namespace N

theorem Ext.T_iff {φ : N 𝔹 → 𝔹} (h : Ext φ) (U : Ult 𝔹) {x y : N 𝔹} (e : U.q x = U.q y) :
    U.T (φ x) ↔ U.T (φ y) :=
  ⟨fun h' => U.mono (h _ _) (U.inf h' (U.q_eq.1 e)),
   fun h' => U.mono (h _ _) (U.inf h' (U.q_eq.1 e.symm))⟩

theorem ext_of_T {φ : N 𝔹 → 𝔹}
    (h : ∀ (U : Ult 𝔹) x y, U.q x = U.q y → U.T (φ x) → U.T (φ y)) : Ext φ := fun x y =>
  le_of_T fun U h' => h U x y (U.q_eq.2 (U.inf_iff.1 h').2) (U.inf_iff.1 h').1

noncomputable def empty : N 𝔹 := mk Empty (fun e => e.elim) (fun e => e.elim)
theorem mem_empty (x : N 𝔹) : mem x empty = ⊥ := by
  unfold mem; exact iSup_of_empty (ι := Empty) _

noncomputable def pr (a c : N 𝔹) : N 𝔹 := mk Bool (fun t => cond t a c) (fun _ => ⊤)
theorem mem_pr (x a c : N 𝔹) : mem x (pr a c) = eqv x a ⊔ eqv x c := by
  unfold mem
  show (⨆ j : Bool, ⊤ ⊓ eqv x (cond j a c)) = _
  rw [iSup_bool_eq]; simp

noncomputable def succ (x : N 𝔹) : N 𝔹 :=
  mk (Option x.ι) (fun o => o.elim x x.f) (fun o => o.elim ⊤ x.b)
theorem mem_succ (z x : N 𝔹) : mem z (succ x) = mem z x ⊔ eqv z x := by
  unfold mem
  show (⨆ j : Option x.ι, j.elim ⊤ x.b ⊓ eqv z (j.elim x x.f)) = _
  rw [iSup_option]; simp [sup_comm]

noncomputable def num : ℕ → N 𝔹 := fun n => Nat.rec empty (fun _ x => succ x) n
noncomputable def om : N 𝔹 := mk ℕ num (fun _ => ⊤)
theorem mem_om (x : N 𝔹) : mem x om = ⨆ n, eqv x (num n) := by
  unfold mem
  show (⨆ j : ℕ, ⊤ ⊓ eqv x (num j)) = _
  simp

noncomputable def sep (a : N 𝔹) (φ : N 𝔹 → 𝔹) : N 𝔹 := mk a.ι a.f (fun i => a.b i ⊓ φ (a.f i))
theorem mem_sep {φ : N 𝔹 → 𝔹} (h : Ext φ) (x a : N 𝔹) : mem x (sep a φ) = mem x a ⊓ φ x := by
  unfold mem
  show (⨆ j : a.ι, a.b j ⊓ φ (a.f j) ⊓ eqv x (a.f j)) = _
  rw [iSup_inf_eq]
  refine iSup_congr fun j => le_antisymm ?_ ?_
  · refine le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right) ?_
    rw [eqv_symm]
    exact (inf_le_inf_right _ inf_le_right).trans (h _ _)
  · refine le_inf (le_inf (inf_le_left.trans inf_le_left) ?_) (inf_le_left.trans inf_le_right)
    exact (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (h x (a.f j))

noncomputable def un (a : N 𝔹) : N 𝔹 :=
  mk (Σ i : a.ι, (a.f i).ι) (fun p => (a.f p.1).f p.2) (fun p => a.b p.1 ⊓ (a.f p.1).b p.2)
theorem mem_un (x a : N 𝔹) : mem x (un a) = ⨆ y, mem y a ⊓ mem x y := by
  apply le_antisymm
  · unfold un
    conv_lhs => unfold mem
    refine iSup_le ?_
    rintro ⟨i, j⟩
    refine le_iSup_of_le (a.f i) (le_inf ((inf_le_left.trans inf_le_left).trans (b_le_mem a i)) ?_)
    exact le_iSup_of_le (f := fun j => (a.f i).b j ⊓ eqv x ((a.f i).f j)) j
      (inf_le_inf_right _ inf_le_right)
  · refine iSup_le fun y => ?_
    conv_lhs => rw [mem, iSup_inf_eq]
    refine iSup_le fun i => ?_
    have h1 : a.b i ⊓ eqv y (a.f i) ⊓ mem x y ≤ a.b i ⊓ mem x (a.f i) :=
      le_inf (inf_le_left.trans inf_le_left)
        ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (mem_congr_right _ _ _))
    refine h1.trans ?_
    conv_lhs => rw [mem, inf_iSup_eq]
    refine iSup_le fun j => ?_
    refine le_iSup_of_le (f := fun p : (Σ i : a.ι, (a.f i).ι) =>
      a.b p.1 ⊓ (a.f p.1).b p.2 ⊓ eqv x ((a.f p.1).f p.2)) ⟨i, j⟩ ?_
    rw [← inf_assoc]

noncomputable def pow (a : N 𝔹) : N 𝔹 :=
  mk (a.ι → 𝔹) (fun χ => mk a.ι a.f (fun i => a.b i ⊓ χ i)) (fun _ => ⊤)
theorem mem_pow (x a : N 𝔹) : mem x (pow a) = ⨅ y, (mem y x ⇨ mem y a) := by
  apply le_antisymm
  · conv_lhs => unfold mem
    refine iSup_le fun χ => le_iInf fun y => le_himp_iff.2 ?_
    have h1 : mem y (mk a.ι a.f (fun i => a.b i ⊓ χ i)) ≤ mem y a := by
      unfold mem
      exact iSup_mono fun i => inf_le_inf_right _ inf_le_left
    refine le_trans ?_ h1
    refine le_trans (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (mem_congr_right _ _ _)
  · refine le_iSup_of_le (f := fun χ : a.ι → 𝔹 =>
      ⊤ ⊓ eqv x (mk a.ι a.f (fun i => a.b i ⊓ χ i))) (fun i => mem (a.f i) x) ?_
    refine le_inf le_top (le_eqv ?_ ?_)
    · intro i
      have h1 : (⨅ y, (mem y x ⇨ mem y a)) ⊓ x.b i ≤ mem (x.f i) x ⊓ mem (x.f i) a :=
        le_inf (inf_le_right.trans (b_le_mem x i))
          ((inf_le_inf (iInf_le _ (x.f i)) (b_le_mem x i)).trans himp_inf_le)
      refine h1.trans ?_
      have := mem_sep (ext_mem_left x) (x.f i) a
      rw [inf_comm, ← this]; exact le_rfl
    · intro i
      exact inf_le_right.trans inf_le_right

end N

namespace Ult
open N FirstOrder
variable (U : Ult 𝔹)

theorem q_ext {a b : U.M} (h : ∀ x, U.E x a ↔ U.E x b) : a = b := U.extensionality a b h
theorem E_pr {x : U.M} {a c : N 𝔹} : U.E x (U.q (pr a c)) ↔ x = U.q a ∨ x = U.q c := by
  obtain ⟨x, rfl⟩ := U.q_surj x
  rw [E_q, mem_pr, sup_iff, q_eq, q_eq]
theorem E_succ {x : U.M} {a : N 𝔹} : U.E x (U.q (succ a)) ↔ U.E x (U.q a) ∨ x = U.q a := by
  obtain ⟨x, rfl⟩ := U.q_surj x
  rw [E_q, mem_succ, sup_iff, q_eq, E_q]
theorem E_empty {x : U.M} : ¬ U.E x (U.q empty) := by
  obtain ⟨x, rfl⟩ := U.q_surj x
  rw [E_q, mem_empty]; exact U.bot
theorem E_sep {x : N 𝔹} {φ : N 𝔹 → 𝔹} (h : Ext φ) {a : N 𝔹} :
    U.E (U.q x) (U.q (sep a φ)) ↔ U.E (U.q x) (U.q a) ∧ U.T (φ x) := by
  rw [E_q, mem_sep h, inf_iff, E_q]

theorem isPair_iff {p : U.M} {a c : N 𝔹} :
    IsPair U.E p (U.q a) (U.q c) ↔ p = U.q (pr a c) := by
  constructor
  · intro h; exact U.q_ext fun x => (h x).trans U.E_pr.symm
  · rintro rfl x; exact U.E_pr
theorem isSucc_iff {p : U.M} {a : N 𝔹} : IsSuccessor U.E p (U.q a) ↔ p = U.q (succ a) := by
  constructor
  · intro h; exact U.q_ext fun x => (h x).trans U.E_succ.symm
  · rintro rfl x; exact U.E_succ
theorem isEmpty_iff {p : U.M} : IsEmptySet U.E p ↔ p = U.q empty := by
  constructor
  · intro h; exact U.q_ext fun x => iff_of_false (h x) U.E_empty
  · rintro rfl x; exact U.E_empty

theorem pr_inj {a c a' c' : N 𝔹} : U.q (pr a c) = U.q (pr a' c') ↔
    (U.q a = U.q a' ∧ U.q c = U.q c') ∨ (U.q a = U.q c' ∧ U.q c = U.q a') := by
  constructor
  · intro h
    have key : ∀ x, (x = U.q a ∨ x = U.q c) ↔ (x = U.q a' ∨ x = U.q c') := fun x => by
      rw [← U.E_pr, ← U.E_pr, h]
    have h1 := key (U.q a)
    have h2 := key (U.q c)
    have h3 := key (U.q a')
    have h4 := key (U.q c')
    grind
  · intro h
    refine U.q_ext fun x => ?_
    rw [U.E_pr, U.E_pr]
    grind

end Ult

noncomputable def N.op (a c : N 𝔹) : N 𝔹 := N.pr (N.pr a a) (N.pr a c)

namespace Ult
open N FirstOrder
variable (U : Ult 𝔹)

theorem op_inj {a c a' c' : N 𝔹} : U.q (op a c) = U.q (op a' c') ↔
    (U.q a = U.q a' ∧ U.q c = U.q c') := by
  unfold op
  rw [pr_inj, pr_inj, pr_inj, pr_inj, pr_inj]
  grind

theorem isOp_iff {p : U.M} {a c : N 𝔹} :
    IsOrderedPair U.E p (U.q a) (U.q c) ↔ p = U.q (op a c) := by
  constructor
  · rintro ⟨l, r, h1, h2, h3⟩
    rw [isPair_iff] at h1 h2
    subst h1 h2
    exact U.isPair_iff.1 h3
  · rintro rfl
    exact ⟨U.q (pr a a), U.q (pr a c), U.isPair_iff.2 rfl, U.isPair_iff.2 rfl, U.isPair_iff.2 rfl⟩

theorem related_iff {r : U.M} {a c : N 𝔹} :
    Related U.E r (U.q a) (U.q c) ↔ U.E (U.q (op a c)) r := by
  constructor
  · rintro ⟨p, h, h'⟩
    rw [isOp_iff] at h
    exact h ▸ h'
  · intro h
    exact ⟨_, U.isOp_iff.2 rfl, h⟩

/-! ### Truth values of formulas -/

noncomputable def tm {α : Type} {n : ℕ} (t : setLanguage.Term (α ⊕ Fin n)) (v : α → N 𝔹)
    (xs : Fin n → N 𝔹) : N 𝔹 :=
  match t with
  | .var i => Sum.elim v xs i
  | .func f _ => Empty.elim f

noncomputable def relVal : ∀ {l : ℕ}, MemSymbol l → (Fin l → N 𝔹) → 𝔹
  | _, .mem, ts => mem (ts 0) (ts 1)

noncomputable def val {α : Type} : ∀ {n : ℕ}, setLanguage.BoundedFormula α n → (α → N 𝔹) →
    (Fin n → N 𝔹) → 𝔹
  | _, .falsum, _, _ => ⊥
  | _, .equal t₁ t₂, v, xs => eqv (tm t₁ v xs) (tm t₂ v xs)
  | _, .rel R ts, v, xs => relVal R (fun i => tm (ts i) v xs)
  | _, .imp φ ψ, v, xs => val φ v xs ⇨ val ψ v xs
  | _, .all φ, v, xs => ⨅ x, val φ v (Fin.snoc xs x)

theorem tm_congr {α : Type} {n : ℕ} (t : setLanguage.Term (α ⊕ Fin n)) {v v' : α → N 𝔹}
    {xs xs' : Fin n → N 𝔹} (h : ∀ i, U.q (v i) = U.q (v' i)) (h' : ∀ i, U.q (xs i) = U.q (xs' i)) :
    U.q (tm t v xs) = U.q (tm t v' xs') := by
  cases t with
  | var i => cases i with
    | inl i => exact h i
    | inr i => exact h' i
  | func f _ => exact Empty.elim f

theorem q_snoc_congr {m : ℕ} {zs zs' : Fin m → N 𝔹} {x y : N 𝔹}
    (h1 : ∀ i, U.q (zs i) = U.q (zs' i)) (h2 : U.q x = U.q y) (i : Fin (m + 1)) :
    U.q ((Fin.snoc zs x : Fin (m + 1) → N 𝔹) i) =
      U.q ((Fin.snoc zs' y : Fin (m + 1) → N 𝔹) i) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using h2
  · simpa using h1 i

theorem val_congr {α : Type} {n : ℕ} (φ : setLanguage.BoundedFormula α n) :
    ∀ {v v' : α → N 𝔹} {xs xs' : Fin n → N 𝔹}, (∀ i, U.q (v i) = U.q (v' i)) →
      (∀ i, U.q (xs i) = U.q (xs' i)) → U.T (val φ v xs) → U.T (val φ v' xs') := by
  induction φ generalizing U with
  | falsum => intro v v' xs xs' _ _ h; exact h
  | equal t₁ t₂ =>
    intro v v' xs xs' h h' h1
    have h1 : U.T (eqv _ _) := h1
    show U.T (eqv _ _)
    rw [← q_eq] at h1 ⊢
    rw [← U.tm_congr t₁ h h', ← U.tm_congr t₂ h h', h1]
  | rel R ts =>
    intro v v' xs xs' h h' h1
    cases R
    have h1 : U.T (mem _ _) := h1
    show U.T (mem _ _)
    rw [← E_q] at h1 ⊢
    rw [← U.tm_congr _ h h', ← U.tm_congr (ts 1) h h']; exact h1
  | imp φ ψ ih1 ih2 =>
    intro v v' xs xs' h h' h1
    have h1 : U.T (_ ⇨ _) := h1
    show U.T (_ ⇨ _)
    rw [himp_iff] at h1 ⊢
    intro h2
    exact ih2 U h h' (h1 (ih1 U (fun i => (h i).symm) (fun i => (h' i).symm) h2))
  | all φ ih =>
    intro v v' xs xs' h h' h1
    have h1 : U.T (⨅ x, val φ v (Fin.snoc xs x)) := h1
    show U.T (⨅ x, val φ v' (Fin.snoc xs' x))
    have he : ∀ (v : α → N 𝔹) xs, Ext (fun x => val φ v (Fin.snoc xs x)) := fun v xs =>
      ext_of_T fun V x y hxy hV => ih V (fun _ => rfl) (V.q_snoc_congr (fun _ => rfl) hxy) hV
    rw [iInf_iff _ (he _ _)] at h1 ⊢
    exact fun x => ih U h (U.q_snoc_congr h' rfl) (h1 x)

theorem val_iff {α : Type} {n : ℕ} (φ : setLanguage.BoundedFormula α n) (v : α → N 𝔹)
    (xs : Fin n → N 𝔹) :
    (letI := setStructure U.E; φ.Realize (fun i => U.q (v i)) (fun i => U.q (xs i))) ↔
      U.T (val φ v xs) := by
  letI := setStructure U.E
  have ht : ∀ {n : ℕ} (t : setLanguage.Term (α ⊕ Fin n)) (xs : Fin n → N 𝔹),
      t.realize (Sum.elim (fun i => U.q (v i)) (fun i => U.q (xs i))) = U.q (tm t v xs) := by
    intro n t xs
    cases t with
    | var i => cases i <;> rfl
    | func f _ => exact Empty.elim f
  induction φ with
  | falsum => exact ⟨fun h => h.elim, fun h => (U.bot h).elim⟩
  | equal t₁ t₂ =>
    show t₁.realize _ = t₂.realize _ ↔ U.T (eqv _ _)
    rw [ht, ht, q_eq]
  | rel R ts =>
    cases R
    show U.E ((ts 0).realize _) ((ts 1).realize _) ↔ U.T (mem _ _)
    rw [ht, ht, E_q]
  | imp φ ψ ih1 ih2 =>
    show (_ → _) ↔ U.T (_ ⇨ _)
    rw [himp_iff]
    exact imp_congr (ih1 xs) (ih2 xs)
  | all φ ih =>
    show (∀ x, _) ↔ U.T (⨅ x, val φ v (Fin.snoc xs x))
    have he : Ext (fun x => val φ v (Fin.snoc xs x)) :=
      ext_of_T fun V x y hxy hV => V.val_congr φ (fun _ => rfl) (fun i => by
        refine Fin.lastCases ?_ (fun i => ?_) i
        · simpa using hxy
        · simp) hV
    rw [iInf_iff _ he]
    have hsn : ∀ x, (fun i => U.q ((Fin.snoc xs x : Fin (_ + 1) → N 𝔹) i)) =
        (Fin.snoc (fun i => U.q (xs i)) (U.q x) : Fin (_ + 1) → U.M) := by
      intro x; funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · intro h x
      refine (ih _).1 ?_
      have := h (U.q x)
      rw [← hsn] at this; exact this
    · intro h x
      obtain ⟨x, rfl⟩ := U.q_surj x
      have := (ih _).2 (h x)
      rw [hsn] at this; exact this

/-- Truth value of a formula with free variables only. -/
noncomputable def fv {n : ℕ} (φ : setLanguage.Formula (Fin n)) (v : Fin n → N 𝔹) : 𝔹 :=
  val φ v (fun i => i.elim0)

theorem fv_iff {n : ℕ} (φ : setLanguage.Formula (Fin n)) (v : Fin n → N 𝔹) :
    Satisfies U.E φ (fun i => U.q (v i)) ↔ U.T (fv φ v) := by
  unfold fv
  rw [← val_iff]
  unfold Satisfies Language.Formula.Realize
  exact iff_of_eq (congrArg _ (funext fun i => i.elim0))

theorem q_cons {n : ℕ} (x : N 𝔹) (v : Fin n → N 𝔹) :
    (Fin.cons (U.q x) (fun i => U.q (v i)) : Fin (n + 1) → U.M) =
      fun i => U.q ((Fin.cons x v : Fin (n + 1) → N 𝔹) i) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem fv_congr {n : ℕ} (φ : setLanguage.Formula (Fin n)) {v v' : Fin n → N 𝔹}
    (h : ∀ i, U.q (v i) = U.q (v' i)) (h' : U.T (fv φ v)) : U.T (fv φ v') :=
  U.val_congr φ h (fun _ => rfl) h'

/-! ### ZF -/

theorem separation : Separation U.E := by
  intro n φ v a
  choose v0 hv using fun i => U.q_surj (v i)
  obtain rfl : (fun i => U.q (v0 i)) = v := funext hv
  obtain ⟨a, rfl⟩ := U.q_surj a
  have he : Ext (fun x => fv φ (Fin.cons x v0)) := ext_of_T fun V x y hxy hV =>
    V.fv_congr φ (fun i => by refine Fin.cases ?_ (fun i => ?_) i <;> simp [hxy]) hV
  refine ⟨U.q (sep a (fun x => fv φ (Fin.cons x v0))), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := U.q_surj x
  rw [U.E_sep he, U.q_cons, U.fv_iff]

theorem replacement : Replacement U.E := by
  intro n φ v a hyp
  choose v0 hv using fun i => U.q_surj (v i)
  obtain rfl : (fun i => U.q (v0 i)) = v := funext hv
  obtain ⟨a, rfl⟩ := U.q_surj a
  set ψ : N 𝔹 → N 𝔹 → 𝔹 := fun x y => fv φ (Fin.cons x (Fin.cons y v0)) with hψ
  have hs : ∀ (V : Ult 𝔹) x y, Satisfies V.E φ (Fin.cons (V.q x) (Fin.cons (V.q y)
      (fun i => V.q (v0 i)))) ↔ V.T (ψ x y) := by
    intro V x y; rw [V.q_cons, V.q_cons, V.fv_iff]
  have hc : ∀ (V : Ult 𝔹) {x y x' y'}, V.q x = V.q x' → V.q y = V.q y' → V.T (ψ x y) →
      V.T (ψ x' y') := by
    intro V x y x' y' h1 h2 h
    rw [← hs] at h ⊢; rw [← h1, ← h2]; exact h
  have e2 : ∀ x, Ext (fun y => ψ x y) := fun x => ext_of_T fun V _ _ h => hc V rfl h
  have e1 : ∀ y, Ext (fun x => ψ x y) := fun y => ext_of_T fun V _ _ h => hc V h rfl
  choose Y hY using fun i : a.ι => full (e2 (a.f i))
  refine ⟨U.q (N.mk a.ι Y (fun i => a.b i ⊓ ψ (a.f i) (Y i))), fun y => ?_⟩
  obtain ⟨y, rfl⟩ := U.q_surj y
  constructor
  · intro h
    have h : U.T (⨆ i : a.ι, a.b i ⊓ ψ (a.f i) (Y i) ⊓ eqv y (Y i)) := h
    have h2 : U.T (⨆ x, mem x a ⊓ ψ x y) := by
      refine U.mono (iSup_le fun i => le_iSup_of_le (a.f i) (le_of_T fun V hV => ?_)) h
      simp only [inf_iff, ← q_eq] at hV ⊢
      exact ⟨V.mono (b_le_mem a i) hV.1.1, hc V rfl hV.2.symm hV.1.2⟩
    rw [iSup_iff _ ((ext_mem_left a).inf (e1 y))] at h2
    obtain ⟨x, hx⟩ := h2
    rw [inf_iff] at hx
    exact ⟨U.q x, hx.1, (hs U x y).2 hx.2⟩
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨x, rfl⟩ := U.q_surj x
    rw [hs] at hxy
    have e3 : ∀ x y', Ext (fun y => ψ x y ⊓ ψ x y' ⇨ eqv y y') := fun x y' =>
      ((e2 x).inf (fun _ _ => inf_le_left)).himp (ext_eqv_left y')
    have e4 : ∀ x y, Ext (fun y' => ψ x y ⊓ ψ x y' ⇨ eqv y y') := fun x y =>
      (Ext.inf (φ := fun _ => ψ x y) (fun _ _ => inf_le_left) (e2 x)).himp (ext_eqv_right y)
    have e5 : ∀ y y', Ext (fun x => ψ x y ⊓ ψ x y' ⇨ eqv y y') := fun y y' =>
      ((e1 y).inf (e1 y')).himp (fun _ _ => inf_le_left)
    have hu : U.T (⨅ x, mem x a ⇨ ⨅ y, ⨅ y', (ψ x y ⊓ ψ x y' ⇨ eqv y y')) := by
      rw [iInf_iff _ ((ext_mem_left a).himp (Ext.iInf fun y => Ext.iInf fun y' => e5 y y'))]
      intro x
      rw [himp_iff]
      intro hx
      rw [iInf_iff _ (Ext.iInf fun y' => e3 x y')]
      intro y
      rw [iInf_iff _ (e4 x y)]
      intro y'
      rw [himp_iff, inf_iff]
      rintro ⟨h1, h2⟩
      rw [← hs] at h1 h2
      rw [← q_eq]
      exact (hyp (U.q x) hx).unique h1 h2
    show U.T (⨆ i : a.ι, a.b i ⊓ ψ (a.f i) (Y i) ⊓ eqv y (Y i))
    have hx : U.T (mem x a) := hx
    refine U.mono ?_ (U.inf (U.inf hx hxy) hu)
    unfold mem
    rw [iSup_inf_eq, iSup_inf_eq]
    refine iSup_mono fun i => le_of_T fun V hV => ?_
    simp only [inf_iff, ← q_eq] at hV ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hV
    have h5 : V.T (ψ (a.f i) y) := hc V h2 rfl h3
    have h6 : V.T (ψ (a.f i) (Y i)) := by rw [hY]; exact V.mono (le_iSup _ y) h5
    refine ⟨⟨h1, h6⟩, V.q_eq.2 ?_⟩
    have h7 := V.mono (iInf_le _ (a.f i)) h4
    rw [himp_iff] at h7
    have h8 := V.mono ((iInf_le _ y).trans (iInf_le _ (Y i))) (h7 (V.mono (b_le_mem a i) h1))
    rw [himp_iff, inf_iff] at h8
    exact h8 ⟨h5, h6⟩

end Ult

namespace Ult
open N FirstOrder
variable (U : Ult 𝔹)

theorem emptySet : EmptySet U.E := ⟨U.q empty, fun _ => U.E_empty⟩
theorem pairing : Pairing U.E := by
  intro a c
  obtain ⟨a, rfl⟩ := U.q_surj a
  obtain ⟨c, rfl⟩ := U.q_surj c
  exact ⟨_, U.isPair_iff.2 rfl⟩
theorem union : OMA.S_mo_301240_c2.Union U.E := by
  intro a
  obtain ⟨a, rfl⟩ := U.q_surj a
  refine ⟨U.q (un a), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := U.q_surj x
  rw [E_q, mem_un, iSup_iff _ ((ext_mem_left a).inf (ext_mem_right x))]
  constructor
  · rintro ⟨y, hy⟩
    rw [inf_iff] at hy
    exact ⟨U.q y, hy.1, hy.2⟩
  · rintro ⟨y, h1, h2⟩
    obtain ⟨y, rfl⟩ := U.q_surj y
    exact ⟨y, U.inf h1 h2⟩
theorem E_pow {x a : N 𝔹} : U.E (U.q x) (U.q (pow a)) ↔ IsSubset U.E (U.q x) (U.q a) := by
  rw [E_q, mem_pow, iInf_iff _ ((ext_mem_left x).himp (ext_mem_left a))]
  constructor
  · intro h y
    obtain ⟨y, rfl⟩ := U.q_surj y
    exact (U.himp_iff).1 (h y)
  · intro h y
    exact U.himp_iff.2 (h (U.q y))
theorem powerSet : PowerSet U.E := by
  intro a
  obtain ⟨a, rfl⟩ := U.q_surj a
  refine ⟨U.q (pow a), fun x => ?_⟩
  obtain ⟨x, rfl⟩ := U.q_surj x
  exact U.E_pow

theorem E_num_om (n : ℕ) : U.E (U.q (num n)) (U.q om) := by
  rw [E_q]; exact U.mono (b_le_mem (om : N 𝔹) n) U.top

theorem inductive_om : IsInductive U.E (U.q om) := by
  refine ⟨⟨U.q empty, fun _ => U.E_empty, U.E_num_om 0⟩, fun x hx => ?_⟩
  obtain ⟨x, rfl⟩ := U.q_surj x
  refine ⟨U.q (succ x), U.isSucc_iff.2 rfl, ?_⟩
  rw [E_q, mem_om] at hx ⊢
  refine U.mono (iSup_le fun n => le_iSup_of_le (n + 1) (le_of_T fun V hV => ?_)) hx
  rw [← q_eq] at hV ⊢
  refine V.q_ext fun z => ?_
  show _ ↔ V.E z (V.q (succ (num n)))
  rw [V.E_succ, V.E_succ, hV]

theorem infinity : Infinity U.E := ⟨_, U.inductive_om⟩

theorem ext_succ {y : N 𝔹} : Ext (fun x => mem (succ x) y) := ext_of_T fun V x x' h h' => by
  rw [← E_q] at h' ⊢
  rwa [show V.q (succ x') = V.q (succ x) from V.q_ext fun z => by rw [V.E_succ, V.E_succ, h] ]

theorem isOmega_om : IsOmega U.E (U.q om) := by
  refine ⟨U.inductive_om, fun a ha x hx => ?_⟩
  obtain ⟨a, rfl⟩ := U.q_surj a
  obtain ⟨x, rfl⟩ := U.q_surj x
  obtain ⟨⟨e, he, he'⟩, hs⟩ := ha
  rw [isEmpty_iff] at he
  subst he
  have h1 : U.T (⨅ x, (mem x a ⇨ mem (succ x) a)) := by
    rw [iInf_iff _ ((ext_mem_left a).himp ext_succ) ]
    intro x
    rw [himp_iff]
    intro hx
    obtain ⟨s, h2, h3⟩ := hs (U.q x) hx
    rw [isSucc_iff] at h2
    subst h2; exact h3
  have h2 : ∀ n, mem empty a ⊓ (⨅ x, (mem x a ⇨ mem (succ x) a)) ≤ mem (num n) a := by
    intro n
    induction n with
    | zero => exact inf_le_left
    | succ n ih =>
      exact (le_inf (inf_le_right.trans (iInf_le _ (num n))) ih).trans himp_inf_le
  rw [E_q, mem_om] at hx
  have h3 := U.inf hx (U.inf he' h1)
  rw [E_q]
  refine U.mono ?_ h3
  rw [iSup_inf_eq]
  refine iSup_le fun n => (inf_le_inf_left _ (h2 n)).trans ?_
  rw [inf_comm, eqv_symm]
  exact mem_congr_left _ _ _

theorem foundation : Foundation U.E := by
  rintro a ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := U.q_surj a
  obtain ⟨x, rfl⟩ := U.q_surj x
  have e0 : ∀ y, Ext (fun x => mem y a ⇨ (mem y x)ᶜ) := fun y =>
    Ext.himp (φ := fun _ => mem y a) (fun _ _ => inf_le_left) (ext_mem_right y).compl
  have e1 : Ext (fun x => mem x a ⊓ ⨅ y, (mem y a ⇨ (mem y x)ᶜ)) :=
    (ext_mem_left a).inf (Ext.iInf e0)
  set R := ⨆ x, (mem x a ⊓ ⨅ y, (mem y a ⇨ (mem y x)ᶜ)) with hR
  have key : ∀ x, mem x a ≤ R := by
    intro x
    induction x with
    | mk ι f b ih =>
      have h1 : mem (N.mk ι f b) a ⊓ (⨅ y, (mem y a ⇨ (mem y (N.mk ι f b))ᶜ)) ≤ R :=
        le_iSup (fun x => mem x a ⊓ ⨅ y, (mem y a ⇨ (mem y x)ᶜ)) (N.mk ι f b)
      have h2 : (⨅ y, (mem y a ⇨ (mem y (N.mk ι f b))ᶜ))ᶜ ≤ R := by
        rw [compl_iInf]
        refine iSup_le fun y => ?_
        rw [himp_eq, compl_sup, compl_compl, compl_compl]
        conv_lhs => rw [mem, iSup_inf_eq]
        refine iSup_le fun i => le_trans (le_of_T fun V hV => ?_) (ih i)
        simp only [inf_iff, ← q_eq] at hV
        have := hV.2
        rw [← E_q] at this ⊢
        exact hV.1.2 ▸ this
      calc mem (N.mk ι f b) a ≤ (mem (N.mk ι f b) a ⊓ (⨅ y, (mem y a ⇨ (mem y (N.mk ι f b))ᶜ))) ⊔
            (mem (N.mk ι f b) a ⊓ (⨅ y, (mem y a ⇨ (mem y (N.mk ι f b))ᶜ))ᶜ) := by
              rw [← inf_sup_left]; simp
        _ ≤ R := sup_le h1 (inf_le_right.trans h2)
  have h2 : U.T R := U.mono (key x) hx
  rw [hR, iSup_iff _ e1] at h2
  obtain ⟨z, hz⟩ := h2
  rw [inf_iff, iInf_iff _ ((ext_mem_left a).himp (ext_mem_left z).compl)] at hz
  refine ⟨U.q z, hz.1, fun y hy => ?_⟩
  obtain ⟨y, rfl⟩ := U.q_surj y
  have := hz.2 y
  rw [himp_iff, compl_iff] at this
  exact this hy

theorem modelsZF : ModelsZF U.E :=
  ⟨U.extensionality, U.emptySet, U.pairing, U.union, U.powerSet, U.infinity, U.foundation,
    U.separation, U.replacement⟩

theorem ext_op_left {φ : N 𝔹 → 𝔹} (h : Ext φ) (c : N 𝔹) : Ext (fun x => φ (op x c)) :=
  ext_of_T fun V x y hxy hV => (h.T_iff V (V.op_inj.2 ⟨hxy, rfl⟩)).1 hV
theorem ext_op_right {φ : N 𝔹 → 𝔹} (h : Ext φ) (c : N 𝔹) : Ext (fun x => φ (op c x)) :=
  ext_of_T fun V x y hxy hV => (h.T_iff V (V.op_inj.2 ⟨rfl, hxy⟩)).1 hV

theorem choice : AxiomOfChoice U.E := by
  classical
  intro a hne
  obtain ⟨a, rfl⟩ := U.q_surj a
  have hY : ∀ i : a.ι, ∃ y, mem y (a.f i) = ⨆ z, mem z (a.f i) := fun i => full (ext_mem_left _)
  choose Y hY using hY
  let r : a.ι → a.ι → Prop := WellOrderingRel
  have wf : WellFounded r := (inferInstance : IsWellFounded a.ι r).wf
  let w : a.ι → 𝔹 := fun i => a.b i ⊓ (⨆ j : {j // r j i}, a.b j.1 ⊓ eqv (a.f i) (a.f j.1))ᶜ
  have w1 : ∀ i, w i ≤ a.b i := fun i => inf_le_left
  have w2 : ∀ (V : Ult 𝔹) i j, V.T (w i) → V.T (w j) → V.q (a.f i) = V.q (a.f j) → i = j := by
    have aux : ∀ (V : Ult 𝔹) i j, r i j → V.T (w i) → V.T (w j) →
        V.q (a.f i) = V.q (a.f j) → False := by
      intro V i j h h1 h2 h3
      refine V.compl_iff.1 (V.mono inf_le_right h2) ?_
      refine V.mono (le_iSup (fun k : {k // r k j} => a.b k.1 ⊓ eqv (a.f j) (a.f k.1)) ⟨i, h⟩) ?_
      exact V.inf (V.mono (w1 i) h1) (V.q_eq.1 h3.symm)
    intro V i j h1 h2 h3
    rcases trichotomous_of r i j with h | h | h
    · exact (aux V i j h h1 h2 h3).elim
    · exact h
    · exact (aux V j i h h2 h1 h3.symm).elim
  have w3 : ∀ X i, a.b i ⊓ eqv X (a.f i) ≤ ⨆ j, w j ⊓ eqv X (a.f j) := by
    intro X i
    induction i using wf.induction with
    | _ i ih =>
      set s := ⨆ j : {j // r j i}, a.b j.1 ⊓ eqv (a.f i) (a.f j.1) with hs
      have h1 : s ⊓ eqv X (a.f i) ≤ ⨆ j, w j ⊓ eqv X (a.f j) := by
        rw [hs, iSup_inf_eq]
        refine iSup_le fun k => le_trans (le_of_T fun V hV => ?_) (ih k.1 k.2)
        simp only [inf_iff, ← q_eq] at hV ⊢
        exact ⟨hV.1.1, hV.2.trans hV.1.2⟩
      calc a.b i ⊓ eqv X (a.f i) = (a.b i ⊓ eqv X (a.f i)) ⊓ s ⊔ (a.b i ⊓ eqv X (a.f i)) ⊓ sᶜ := by
            rw [← inf_sup_left]; simp
        _ ≤ _ := sup_le
            ((le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans h1)
            (le_trans (le_inf (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
              (inf_le_left.trans inf_le_right)) (le_iSup (fun j => w j ⊓ eqv X (a.f j)) i))
  let g : N 𝔹 := N.mk a.ι (fun i => op (a.f i) (Y i)) w
  have hg : ∀ (V : Ult 𝔹) X Z, V.T (mem (op X Z) g) ↔
      V.T (⨆ i, w i ⊓ (eqv X (a.f i) ⊓ eqv Z (Y i))) := by
    intro V X Z
    have : mem (op X Z) g = ⨆ i, w i ⊓ (eqv X (a.f i) ⊓ eqv Z (Y i)) := by
      show (⨆ i : a.ι, w i ⊓ eqv (op X Z) (op (a.f i) (Y i))) = _
      refine iSup_congr fun i => congrArg _ (le_antisymm ?_ ?_) <;>
      · refine le_of_T fun V hV => ?_
        simp only [inf_iff, ← q_eq, op_inj] at hV ⊢
        exact hV
    rw [this]
  refine ⟨U.q g, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨p, rfl⟩ := U.q_surj p
    have hp : U.T (⨆ i : a.ι, w i ⊓ eqv p (op (a.f i) (Y i))) := hp
    have h1 : U.T (⨆ X, ⨆ Z, mem X a ⊓ eqv p (op X Z)) := by
      refine U.mono (iSup_le fun i => le_iSup_of_le (a.f i) (le_iSup_of_le (Y i)
        (inf_le_inf_right _ ((w1 i).trans (b_le_mem a i))))) hp
    rw [iSup_iff _ (Ext.iSup fun Z => (ext_mem_left a).inf
      (ext_op_left (φ := fun t => eqv p t) (ext_eqv_right p) Z))] at h1
    obtain ⟨X, hX⟩ := h1
    rw [iSup_iff _ (Ext.inf (φ := fun _ => mem X a) (fun _ _ => inf_le_left)
      (ext_op_right (φ := fun t => eqv p t) (ext_eqv_right p) X))] at hX
    obtain ⟨Z, hZ⟩ := hX
    rw [inf_iff, ← q_eq] at hZ
    exact ⟨U.q X, U.q Z, hZ.1, U.isOp_iff.2 hZ.2⟩
  · intro x hx
    obtain ⟨X, rfl⟩ := U.q_surj x
    have h1 : U.T (⨆ Z, mem (op X Z) g) := by
      have h2 : U.T (⨆ j, w j ⊓ eqv X (a.f j)) := U.mono (iSup_le fun i => w3 X i) hx
      refine U.mono (iSup_le fun j => le_iSup_of_le (Y j) (le_of_T fun V hV => ?_)) h2
      rw [hg]
      refine V.mono (le_iSup (fun i => w i ⊓ (eqv X (a.f i) ⊓ eqv (Y j) (Y i))) j) ?_
      simp only [inf_iff, ← q_eq] at hV ⊢
      exact ⟨hV.1, hV.2, trivial⟩
    rw [iSup_iff _ (ext_op_right (ext_mem_left g) X)] at h1
    obtain ⟨Z, hZ⟩ := h1
    refine ⟨U.q Z, U.related_iff.2 hZ, fun Z' hZ' => ?_⟩
    obtain ⟨Z', rfl⟩ := U.q_surj Z'
    replace hZ' := U.related_iff.1 hZ'
    rw [E_q, hg] at hZ'
    rw [hg] at hZ
    rw [q_eq]
    refine U.mono ?_ (U.inf hZ' hZ)
    rw [iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_of_T fun V hV => ?_
    simp only [inf_iff, ← q_eq] at hV ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hV
    obtain rfl := w2 V i j h1 h4 (h2.symm.trans h5)
    exact h3.trans h6.symm
  · intro x z hxz
    obtain ⟨X, rfl⟩ := U.q_surj x
    obtain ⟨Z, rfl⟩ := U.q_surj z
    replace hxz := U.related_iff.1 hxz
    rw [E_q, hg] at hxz
    have hn : U.T (⨅ X, (mem X a ⇨ ⨆ z, mem z X)) := by
      rw [iInf_iff _ ((ext_mem_left a).himp (Ext.iSup fun z => ext_mem_right z))]
      intro X
      rw [himp_iff, iSup_iff _ (ext_mem_left X)]
      intro hX
      obtain ⟨y, hy⟩ := hne (U.q X) hX
      obtain ⟨y, rfl⟩ := U.q_surj y
      exact ⟨y, hy⟩
    rw [E_q]
    refine U.mono ?_ (U.inf hxz hn)
    rw [iSup_inf_eq]
    refine iSup_le fun i => le_of_T fun V hV => ?_
    simp only [inf_iff, ← q_eq] at hV
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hV
    have h5 := V.himp_iff.1 (V.mono (iInf_le _ (a.f i)) h4)
      (V.mono ((w1 i).trans (b_le_mem a i)) h1)
    rw [← hY] at h5
    rw [← E_q] at h5 ⊢
    rw [h2, h3]; exact h5

end Ult


/-! ### Transfer from `Type 1` to `Type` -/

namespace BV
open FirstOrder

/-- Some formula expresses `R0` over types and `R1` over `Type 1`. -/
def Df {α : Type} (R0 : ∀ (M : Type) (_ : M → M → Prop), (α → M) → Prop)
    (R1 : ∀ (M : Type 1) (_ : M → M → Prop), (α → M) → Prop) : Prop :=
  ∃ φ : setLanguage.Formula α,
    (∀ M E v, (letI := setStructure E; φ.Realize v) ↔ R0 M E v) ∧
    (∀ M E v, (letI := setStructure E; φ.Realize v) ↔ R1 M E v)

def memSym : setLanguage.Relations 2 := MemSymbol.mem

namespace Df
variable {α : Type}

theorem mem (i j : α) : Df (fun _ E v => E (v i) (v j)) (fun _ E v => E (v i) (v j)) :=
  ⟨Language.Relations.formula memSym
    (fun k => Language.Term.var (if k = 0 then i else j)), by
    constructor <;>
    · intro M E v
      letI := setStructure E
      rw [Language.Formula.realize_rel]
      exact Iff.rfl⟩
theorem eq (i j : α) : Df (fun _ _ v => v i = v j) (fun _ _ v => v i = v j) :=
  ⟨Language.Term.equal (Language.Term.var i) (Language.Term.var j), by
    constructor <;>
    · intro M E v
      letI := setStructure E
      rw [Language.Formula.realize_equal]
      exact Iff.rfl⟩
theorem imp {R0 R1 S0 S1} (h : Df (α := α) R0 R1) (h' : Df (α := α) S0 S1) :
    Df (fun M E v => R0 M E v → S0 M E v) (fun M E v => R1 M E v → S1 M E v) := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨ψ, h3, h4⟩ := h'
  refine ⟨φ.imp ψ, fun M E v => ?_, fun M E v => ?_⟩
  · letI := setStructure E
    exact Language.Formula.realize_imp.trans (imp_congr (h1 M E v) (h3 M E v))
  · letI := setStructure E
    exact Language.Formula.realize_imp.trans (imp_congr (h2 M E v) (h4 M E v))
theorem fls : Df (α := α) (fun _ _ _ => False) (fun _ _ _ => False) :=
  ⟨⊥, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
theorem congr {R0 R1 S0 S1} (h : Df (α := α) R0 R1) (h0 : ∀ M E v, R0 M E v ↔ S0 M E v)
    (h1 : ∀ M E v, R1 M E v ↔ S1 M E v) : Df S0 S1 := by
  obtain ⟨φ, h2, h3⟩ := h
  exact ⟨φ, fun M E v => (h2 M E v).trans (h0 M E v), fun M E v => (h3 M E v).trans (h1 M E v)⟩
theorem not {R0 R1} (h : Df (α := α) R0 R1) :
    Df (fun M E v => ¬ R0 M E v) (fun M E v => ¬ R1 M E v) := h.imp fls
theorem and {R0 R1 S0 S1} (h : Df (α := α) R0 R1) (h' : Df (α := α) S0 S1) :
    Df (fun M E v => R0 M E v ∧ S0 M E v) (fun M E v => R1 M E v ∧ S1 M E v) :=
  (h.imp h'.not).not.congr (fun _ _ _ => by tauto) (fun _ _ _ => by tauto)
theorem or {R0 R1 S0 S1} (h : Df (α := α) R0 R1) (h' : Df (α := α) S0 S1) :
    Df (fun M E v => R0 M E v ∨ S0 M E v) (fun M E v => R1 M E v ∨ S1 M E v) :=
  (h.not.imp h').congr (fun _ _ _ => by tauto) (fun _ _ _ => by tauto)
theorem iff {R0 R1 S0 S1} (h : Df (α := α) R0 R1) (h' : Df (α := α) S0 S1) :
    Df (fun M E v => R0 M E v ↔ S0 M E v) (fun M E v => R1 M E v ↔ S1 M E v) :=
  ((h.imp h').and (h'.imp h)).congr (fun _ _ _ => by tauto) (fun _ _ _ => by tauto)

/-- The formula `∀ x, φ`, with `x` the variable `none`. -/
noncomputable def allF (φ : setLanguage.Formula (Option α)) : setLanguage.Formula α :=
  (Language.BoundedFormula.relabel (n := 1) (k := 0)
    (fun o : Option α => (o.elim (Sum.inr 0) Sum.inl : α ⊕ Fin 1)) φ).all

theorem realize_allF {M : Type*} [setLanguage.Structure M] (φ : setLanguage.Formula (Option α))
    (v : α → M) : (allF φ).Realize v ↔ ∀ x, φ.Realize (fun o => o.elim x v) := by
  unfold allF
  show (∀ x, _) ↔ _
  refine forall_congr' fun x => ?_
  rw [Language.BoundedFormula.realize_relabel]
  unfold Language.Formula.Realize
  refine iff_of_eq (congrArg₂ _ (funext fun o => ?_) (funext fun i => i.elim0))
  cases o with
  | none => simp [Fin.snoc]
  | some a => simp

theorem all {S0 : ∀ (M : Type) (_ : M → M → Prop), (α → M) → M → Prop}
    {S1 : ∀ (M : Type 1) (_ : M → M → Prop), (α → M) → M → Prop}
    (h : Df (α := Option α) (fun M E w => S0 M E (fun a => w (some a)) (w none))
      (fun M E w => S1 M E (fun a => w (some a)) (w none))) :
    Df (fun M E v => ∀ x, S0 M E v x) (fun M E v => ∀ x, S1 M E v x) := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨allF φ, fun M E v => ?_, fun M E v => ?_⟩
  · letI := setStructure E
    exact (realize_allF φ v).trans (forall_congr' fun x => h1 M E _)
  · letI := setStructure E
    exact (realize_allF φ v).trans (forall_congr' fun x => h2 M E _)
theorem ex {S0 : ∀ (M : Type) (_ : M → M → Prop), (α → M) → M → Prop}
    {S1 : ∀ (M : Type 1) (_ : M → M → Prop), (α → M) → M → Prop}
    (h : Df (α := Option α) (fun M E w => S0 M E (fun a => w (some a)) (w none))
      (fun M E w => S1 M E (fun a => w (some a)) (w none))) :
    Df (fun M E v => ∃ x, S0 M E v x) (fun M E v => ∃ x, S1 M E v x) :=
  (all (S0 := fun M E v x => ¬ S0 M E v x) (S1 := fun M E v x => ¬ S1 M E v x) h.not).not.congr
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

theorem sat {n : ℕ} (φ : setLanguage.Formula (Fin n)) (t : Fin n → α) :
    Df (fun _ E w => Satisfies E φ (fun i => w (t i)))
      (fun _ E w => Satisfies E φ (fun i => w (t i))) :=
  ⟨φ.relabel t, by
    constructor <;>
    · intro M E v
      letI := setStructure E
      exact Language.Formula.realize_relabel⟩
theorem sat1 {n : ℕ} (φ : setLanguage.Formula (Fin (n + 1))) (i : α) (t : Fin n → α) :
    Df (fun _ E w => Satisfies E φ (Fin.cons (w i) (fun k => w (t k))))
      (fun _ E w => Satisfies E φ (Fin.cons (w i) (fun k => w (t k)))) := by
  refine (sat φ (Fin.cons i t)).congr ?_ ?_ <;>
  · intro M E w
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    refine Fin.cases ?_ (fun k => ?_) k <;> rfl
theorem sat2 {n : ℕ} (φ : setLanguage.Formula (Fin (n + 2))) (i j : α) (t : Fin n → α) :
    Df (fun _ E w => Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (fun k => w (t k)))))
      (fun _ E w => Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (fun k => w (t k))))) := by
  refine (sat φ (Fin.cons i (Fin.cons j t))).congr ?_ ?_ <;>
  · intro M E w
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun k => ?_) k) k <;> rfl

/-- Universal closure over a tuple. -/
theorem alls {n : ℕ} {R0 R1} (h : Df (α := Fin n) R0 R1) :
    Df (α := Empty) (fun M E _ => ∀ v, R0 M E v) (fun M E _ => ∀ v, R1 M E v) := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨(Language.BoundedFormula.relabel (n := n) (k := 0) Sum.inr φ).alls,
    fun M E v => ?_, fun M E v => ?_⟩
  · letI := setStructure E
    refine Language.BoundedFormula.realize_alls.trans (forall_congr' fun x => ?_)
    exact (Language.Formula.realize_relabel_sumInr φ).trans (h1 M E x)
  · letI := setStructure E
    refine Language.BoundedFormula.realize_alls.trans (forall_congr' fun x => ?_)
    exact (Language.Formula.realize_relabel_sumInr φ).trans (h2 M E x)

theorem separation : ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))), Df (α := Empty)
    (fun M E _ => ∀ (v : Fin n → M) (a : M),
      ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v))
    (fun M E _ => ∀ (v : Fin n → M) (a : M),
      ∃ b, ∀ x, E x b ↔ E x a ∧ Satisfies E φ (Fin.cons x v)) := by
  intro n φ
  refine alls ?_
  refine all ?_; beta_reduce
  refine ex ?_; beta_reduce
  refine all ?_; beta_reduce
  exact (mem _ _).iff ((mem _ _).and (sat1 φ none (fun i => some (some (some i)))))

theorem replacement : ∀ (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))), Df (α := Empty)
    (fun M E _ => ∀ (v : Fin n → M) (a : M),
      (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
        ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v)))
    (fun M E _ => ∀ (v : Fin n → M) (a : M),
      (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y v))) →
        ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y v))) := by
  intro n φ
  unfold ExistsUnique
  refine alls ?_
  refine all ?_; beta_reduce
  refine imp ?_ ?_
  · refine all ?_; beta_reduce
    refine (mem _ _).imp ?_
    refine ex ?_; beta_reduce
    refine and (sat2 φ (some none) none (fun i => some (some (some i)))) ?_
    refine all ?_; beta_reduce
    exact (sat2 φ (some (some none)) none (fun i => some (some (some (some i))))).imp (eq _ _)
  · refine ex ?_; beta_reduce
    refine all ?_; beta_reduce
    refine (mem _ _).iff ?_
    refine ex ?_; beta_reduce
    exact (mem _ _).and (sat2 φ none (some none) (fun i => some (some (some (some i)))))

end Df

/-- The part of the statement which is a single sentence. -/
def Core {M : Type*} (E : M → M → Prop) : Prop :=
  (Extensionality E ∧ EmptySet E ∧ Pairing E ∧ OMA.S_mo_301240_c2.Union E ∧ PowerSet E ∧
    Infinity E ∧ Foundation E) ∧ AxiomOfChoice E ∧
    ∃ w B, IsOmega E w ∧ IsUnbounded E w B ∧
      (∀ D, IsUnbounded E w D → CardLE E B D) ∧
      (∃ F, HasSFIP E w F ∧ ¬ HasPseudoIntersection E w F ∧
        CardLE E F B ∧ ¬ CardLE E B F) ∧
      ∃ X, IsQSet E w X ∧ CardLE E B X

theorem Df.core : Df (α := Empty) (fun _ E _ => Core E) (fun _ E _ => Core E) := by
  unfold Core Extensionality EmptySet Pairing OMA.S_mo_301240_c2.Union PowerSet Infinity Foundation
    AxiomOfChoice IsOmega IsUnbounded HasSFIP HasPseudoIntersection IsQSet IsInductive IsBairePoint
    EventuallyLE IsFiniteIn CardLE IsInjection IsFunctionOn IsRelativelyClosed Related IsOrderedPair
    IsPair IsSuccessor IsSubset IsEmptySet ExistsUnique
  repeat' first
    | exact Df.mem _ _
    | exact Df.eq _ _
    | refine Df.and ?_ ?_
    | refine Df.or ?_ ?_
    | refine Df.iff ?_ ?_
    | refine Df.not ?_
    | refine Df.imp ?_ ?_
    | (refine Df.all ?_; beta_reduce)
    | (refine Df.ex ?_; beta_reduce)

theorem transfer {M : Type 1} [Infinite M] (E : M → M → Prop) (hZ : ModelsZF E) (hC : Core E) :
    ∃ (N : Type) (E' : N → N → Prop), ModelsZF E' ∧ Core E' := by
  letI := setStructure E
  obtain ⟨N, hN, -⟩ := Language.exists_elementaryEmbedding_card_eq setLanguage M
    (max Cardinal.aleph0 setLanguage.card) (le_max_left _ _) (by simp)
  have hee : N ≅[setLanguage] M := by
    rcases hN with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact e.elementarilyEquivalent
    · exact e.elementarilyEquivalent.symm
  let E' : N → N → Prop := fun a b => Language.Structure.RelMap (L := setLanguage) (n := 2)
    MemSymbol.mem ![a, b]
  have hS : N.str = setStructure E' := by
    refine Language.Structure.ext ?_ ?_
    · funext n f; exact Empty.elim f
    · funext n r v
      cases r
      show _ = Language.Structure.RelMap (L := setLanguage) (n := 2) MemSymbol.mem ![v 0, v 1]
      refine congrArg _ (funext fun i => ?_)
      fin_cases i <;> rfl
  have key : ∀ {R0 R1}, Df (α := Empty) R0 R1 → R1 M E (fun e => e.elim) →
      R0 N E' (fun e => e.elim) := by
    rintro R0 R1 ⟨φ, h0, h1⟩ h
    refine (h0 N E' _).1 ?_
    have h2 : (letI := setStructure E; φ.Realize (fun e : Empty => (e.elim : M))) := (h1 M E _).2 h
    rw [← hS]
    have h3 := hee.realize_sentence φ
    have e1 : (fun e : Empty => (e.elim : M)) = default := Subsingleton.elim _ _
    have e2 : (fun e : Empty => (e.elim : N)) = default := Subsingleton.elim _ _
    rw [e1] at h2
    rw [e2]
    exact h3.2 h2
  have hC' : Core E' := key Df.core hC
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hZ
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, -⟩ := id hC'
  refine ⟨N, E', ⟨b1, b2, b3, b4, b5, b6, b7, fun n φ => ?_, fun n φ => ?_⟩, hC'⟩
  · exact key (Df.separation n φ) (a8 n φ)
  · exact key (Df.replacement n φ) (a9 n φ)

end BV

/-! ### Definable statements have Boolean values -/
namespace BV
open N
variable {𝔹 : Type} [CompleteBooleanAlgebra 𝔹]

/-- A term: a variable or a parameter. -/
def Tm {α : Type} (t : ∀ U : Ult 𝔹, (α → U.M) → U.M) : Prop :=
  ∃ τ : (α → N 𝔹) → N 𝔹, ∀ U v, t U (fun a => U.q (v a)) = U.q (τ v)

/-- `R` has a Boolean value, uniformly in the ultrafilter. -/
def BD {α : Type} (R : ∀ U : Ult 𝔹, (α → U.M) → Prop) : Prop :=
  ∃ φ : (α → N 𝔹) → 𝔹, ∀ U v, U.T (φ v) ↔ R U (fun a => U.q (v a))

theorem Tm.var {α : Type} (i : α) : Tm (𝔹 := 𝔹) (fun _ v => v i) := ⟨fun v => v i, fun _ _ => rfl⟩
theorem Tm.const {α : Type} (p : N 𝔹) : Tm (α := α) (fun U _ => U.q p) := ⟨fun _ => p, fun _ _ => rfl⟩

namespace BD
variable {α : Type}

theorem mem {t s : ∀ U : Ult 𝔹, (α → U.M) → U.M} (ht : Tm t) (hs : Tm s) :
    BD (fun U v => U.E (t U v) (s U v)) := by
  obtain ⟨τ, h⟩ := ht
  obtain ⟨σ, h'⟩ := hs
  exact ⟨fun v => N.mem (τ v) (σ v), fun U v => by
    show U.T (N.mem (τ v) (σ v)) ↔ U.E (t U _) (s U _)
    rw [h, h', U.E_q]⟩
theorem eq {t s : ∀ U : Ult 𝔹, (α → U.M) → U.M} (ht : Tm t) (hs : Tm s) :
    BD (fun U v => t U v = s U v) := by
  obtain ⟨τ, h⟩ := ht
  obtain ⟨σ, h'⟩ := hs
  exact ⟨fun v => eqv (τ v) (σ v), fun U v => by
    show U.T (eqv (τ v) (σ v)) ↔ t U _ = s U _
    rw [h, h', U.q_eq]⟩
theorem cst (b : 𝔹) : BD (α := α) (fun U _ => U.T b) := ⟨fun _ => b, fun _ _ => Iff.rfl⟩
theorem tru : BD (𝔹 := 𝔹) (α := α) (fun _ _ => True) :=
  ⟨fun _ => ⊤, fun U _ => iff_of_true U.top trivial⟩
theorem fls : BD (𝔹 := 𝔹) (α := α) (fun _ _ => False) :=
  ⟨fun _ => ⊥, fun U _ => iff_of_false U.bot id⟩
theorem and {R S : ∀ U : Ult 𝔹, (α → U.M) → Prop} (h : BD R) (h' : BD S) :
    BD (fun U v => R U v ∧ S U v) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨fun v => φ v ⊓ ψ v, fun U v => by rw [U.inf_iff, h, h']⟩
theorem or {R S : ∀ U : Ult 𝔹, (α → U.M) → Prop} (h : BD R) (h' : BD S) :
    BD (fun U v => R U v ∨ S U v) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨fun v => φ v ⊔ ψ v, fun U v => by rw [U.sup_iff, h, h']⟩
theorem imp {R S : ∀ U : Ult 𝔹, (α → U.M) → Prop} (h : BD R) (h' : BD S) :
    BD (fun U v => R U v → S U v) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨fun v => φ v ⇨ ψ v, fun U v => by rw [U.himp_iff, h, h']⟩
theorem not {R : ∀ U : Ult 𝔹, (α → U.M) → Prop} (h : BD R) : BD (fun U v => ¬ R U v) :=
  h.imp fls
theorem iff {R S : ∀ U : Ult 𝔹, (α → U.M) → Prop} (h : BD R) (h' : BD S) :
    BD (fun U v => R U v ↔ S U v) := by
  obtain ⟨φ, h1⟩ := (h.imp h').and (h'.imp h)
  exact ⟨φ, fun U v => (h1 U v).trans iff_iff_implies_and_implies.symm⟩

theorem ext_opt {φ : (Option α → N 𝔹) → 𝔹} {R : ∀ U : Ult 𝔹, (Option α → U.M) → Prop}
    (h : ∀ U v, U.T (φ v) ↔ R U (fun a => U.q (v a))) (v : α → N 𝔹) :
    Ext (fun z => φ (fun o => o.elim z v)) := ext_of_T fun U x y e hx => by
  rw [h] at hx ⊢
  convert hx using 2 with o
  cases o with
  | none => exact e.symm
  | some a => rfl
theorem q_opt (U : Ult 𝔹) (z : N 𝔹) (v : α → N 𝔹) :
    (fun o : Option α => U.q (o.elim z v)) = fun o => o.elim (U.q z) (fun a => U.q (v a)) := by
  funext o; cases o <;> rfl

theorem all {S : ∀ U : Ult 𝔹, (α → U.M) → U.M → Prop}
    (h : BD (α := Option α) (fun U v => S U (fun a => v (some a)) (v none))) :
    BD (fun U v => ∀ x, S U v x) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun v => ⨅ z, φ (fun o => o.elim z v), fun U v => ?_⟩
  rw [U.iInf_iff (ext_opt (R := fun U v => S U (fun a => v (some a)) (v none)) h v)]
  constructor
  · intro H x
    obtain ⟨x, rfl⟩ := U.q_surj x
    exact (h U _).1 (H x)
  · intro H z
    exact (h U _).2 (H (U.q z))
theorem ex {S : ∀ U : Ult 𝔹, (α → U.M) → U.M → Prop}
    (h : BD (α := Option α) (fun U v => S U (fun a => v (some a)) (v none))) :
    BD (fun U v => ∃ x, S U v x) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun v => ⨆ z, φ (fun o => o.elim z v), fun U v => ?_⟩
  rw [U.iSup_iff (ext_opt (R := fun U v => S U (fun a => v (some a)) (v none)) h v)]
  constructor
  · rintro ⟨z, H⟩
    exact ⟨U.q z, (h U _).1 H⟩
  · rintro ⟨x, H⟩
    obtain ⟨x, rfl⟩ := U.q_surj x
    exact ⟨x, (h U _).2 H⟩

theorem one {R : ∀ U : Ult 𝔹, U.M → Prop} (h : BD (α := Unit) (fun U v => R U (v ()))) :
    ∃ φ : N 𝔹 → 𝔹, Ext φ ∧ ∀ U z, U.T (φ z) ↔ R U (U.q z) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨fun z => φ (fun _ => z), ext_of_T fun U x y e hx => ?_, fun U z => h U _⟩
  have := (h U _).1 hx
  refine (h U _).2 ?_
  simpa only [e] using this
theorem zero {R : Ult 𝔹 → Prop} (h : BD (α := Empty) (fun U _ => R U)) :
    ∃ b : 𝔹, ∀ U, U.T b ↔ R U := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ (fun e => e.elim), fun U => h U _⟩
end BD

/-- From generators at every ultrafilter to all elements. -/
theorem ball {I : Type} {g : I → N 𝔹} {b : I → 𝔹} {a : 𝔹} (R : ∀ U : Ult 𝔹, U.M → Prop)
    (h : BD (α := Unit) (fun U v => R U (v ())))
    (H : ∀ (V : Ult 𝔹) i, V.T a → V.T (b i) → R V (V.q (g i))) {U : Ult 𝔹} (ha : U.T a) :
    ∀ m, U.E m (U.q (mk I g b)) → R U m := by
  obtain ⟨φ, he, hφ⟩ := h.one
  intro m hm
  obtain ⟨z, rfl⟩ := U.q_surj m
  rw [← hφ]
  have h1 : a ⊓ N.mem z (mk I g b) ≤ φ z := by
    unfold N.mem
    rw [inf_iSup_eq]
    refine iSup_le fun i => le_of_T fun V hV => ?_
    obtain ⟨h1, h2, h3⟩ : V.T a ∧ V.T (b i) ∧ V.T (eqv z (g i)) := by
      rwa [V.inf_iff, V.inf_iff] at hV
    rw [he.T_iff V (V.q_eq.2 h3), hφ]
    exact H V i h1 h2
  exact U.mono h1 (U.inf ha hm)

theorem bex {I : Type} {g : I → N 𝔹} {b φ : I → 𝔹} (R : ∀ U : Ult 𝔹, U.M → Prop)
    (h : BD (α := Unit) (fun U v => R U (v ())))
    (H : ∀ (V : Ult 𝔹) i, V.T (φ i) → V.T (b i) ∧ R V (V.q (g i))) {U : Ult 𝔹}
    (hU : U.T (⨆ i, φ i)) : ∃ m, U.E m (U.q (mk I g b)) ∧ R U m := by
  obtain ⟨ψ, he, hψ⟩ := h.one
  have h1 : (⨆ i, φ i) ≤ ⨆ z, (N.mem z (mk I g b) ⊓ ψ z) := by
    refine iSup_le fun i => le_iSup_of_le (g i) (le_of_T fun V hV => ?_)
    obtain ⟨h2, h3⟩ := H V i hV
    exact V.inf (V.mono (b_le_mem (mk I g b) i) h2) ((hψ V _).2 h3)
  obtain ⟨z, hz⟩ := (U.iSup_iff ((ext_mem_left _).inf he)).1 (U.mono h1 hU)
  rw [U.inf_iff] at hz
  exact ⟨U.q z, hz.1, (hψ U z).1 hz.2⟩

theorem T_iInf {I : Type*} {r : 𝔹} {c : I → 𝔹} (H : ∀ (V : Ult 𝔹) i, V.T r → V.T (c i))
    {U : Ult 𝔹} (hr : U.T r) : U.T (⨅ i, c i) :=
  U.mono (le_iInf fun i => le_of_T fun V => H V i) hr

theorem T_iSup {I : Type*} {r : 𝔹} {c : I → 𝔹} (H : ∀ (V : Ult 𝔹) i, V.T (c i) → V.T r)
    {U : Ult 𝔹} (hr : U.T (⨆ i, c i)) : U.T r :=
  U.mono (iSup_le fun i => le_of_T fun V => H V i) hr

/-- Whatever holds at every ultrafilter of the algebra has value `⊤`. -/
theorem eq_top_of_T {a : 𝔹} (h : ∀ U : Ult 𝔹, U.T a) : a = ⊤ :=
  top_le_iff.1 (le_of_T fun U _ => h U)

/-! ### Numerals -/
theorem E_num {U : Ult 𝔹} {x : U.M} {n : ℕ} : U.E x (U.q (num n)) ↔ ∃ m < n, x = U.q (num m) := by
  induction n with
  | zero => exact iff_of_false U.E_empty (by simp)
  | succ n ih =>
    show U.E x (U.q (succ (num n))) ↔ _
    rw [U.E_succ, ih]
    constructor
    · rintro (⟨m, h, rfl⟩ | rfl)
      · exact ⟨m, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩
    · rintro ⟨m, h, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Or.inl ⟨m, h, rfl⟩
      · exact Or.inr rfl

theorem num_irrefl {U : Ult 𝔹} (x : U.M) : ¬ U.E x x := by
  intro h
  obtain ⟨z, rfl⟩ := U.q_surj x
  obtain ⟨y, h1, h2⟩ := U.foundation (U.q (pr z z)) ⟨U.q z, U.E_pr.2 (Or.inl rfl)⟩
  rw [U.E_pr, or_self] at h1
  subst h1
  exact h2 _ (U.E_pr.2 (Or.inl rfl)) h

theorem num_inj {U : Ult 𝔹} {m n : ℕ} : U.q (num m : N 𝔹) = U.q (num n) ↔ m = n := by
  constructor
  · intro h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · exact num_irrefl (U.q (num n)) (E_num.2 ⟨m, h', h.symm⟩)
    · exact num_irrefl (U.q (num m)) (E_num.2 ⟨n, h', h⟩)
  · rintro rfl; rfl

theorem E_num_num {U : Ult 𝔹} {m n : ℕ} : U.E (U.q (num m : N 𝔹)) (U.q (num n)) ↔ m < n := by
  rw [E_num]
  constructor
  · rintro ⟨k, hk, h⟩
    rw [num_inj] at h; omega
  · intro h; exact ⟨m, h, rfl⟩

end BV

/-! ### Names for families, sets of naturals and functions -/
namespace BV
open N
variable {𝔹 : Type} [CompleteBooleanAlgebra 𝔹]

noncomputable def Fam {I : Type} (g : I → N 𝔹) : N 𝔹 := mk I g (fun _ => ⊤)
noncomputable def setN (P : ℕ → 𝔹) : N 𝔹 := mk ℕ num P
noncomputable def fnN (f : ℕ → ℕ → 𝔹) : N 𝔹 :=
  mk (ℕ × ℕ) (fun p => op (num p.1) (num p.2)) (fun p => f p.1 p.2)

theorem E_mk {I : Type} {g : I → N 𝔹} {b : I → 𝔹} {a : 𝔹} {i : I}
    (h : ∀ (V : Ult 𝔹) j, V.T a → V.q (g i) = V.q (g j) → j = i) {U : Ult 𝔹} (ha : U.T a) :
    U.E (U.q (g i)) (U.q (mk I g b)) ↔ U.T (b i) := by
  constructor
  · intro hm
    have h1 : a ⊓ N.mem (g i) (mk I g b) ≤ b i := by
      unfold N.mem
      rw [inf_iSup_eq]
      refine iSup_le fun j => le_of_T fun V hV => ?_
      obtain ⟨h1, h2, h3⟩ : V.T a ∧ V.T (b j) ∧ V.T (eqv (g i) (g j)) := by
        rwa [V.inf_iff, V.inf_iff] at hV
      have := h V j h1 (V.q_eq.2 h3)
      subst this; exact h2
    exact U.mono h1 (U.inf ha hm)
  · intro hb
    exact U.mono (b_le_mem (mk I g b) i) hb

theorem E_Fam {I : Type} {g : I → N 𝔹} (i : I) {U : Ult 𝔹} : U.E (U.q (g i)) (U.q (Fam g)) :=
  U.mono (b_le_mem (Fam g) i) U.top

theorem E_setN {P : ℕ → 𝔹} {n : ℕ} {U : Ult 𝔹} : U.E (U.q (num n)) (U.q (setN P)) ↔ U.T (P n) :=
  E_mk (g := num) (a := ⊤) (fun _ _ _ h => (num_inj.1 h).symm) U.top

theorem E_fnN {f : ℕ → ℕ → 𝔹} {n m : ℕ} {U : Ult 𝔹} :
    Related U.E (U.q (fnN f)) (U.q (num n)) (U.q (num m)) ↔ U.T (f n m) := by
  rw [U.related_iff]
  refine E_mk (I := ℕ × ℕ) (g := fun p => op (num p.1) (num p.2)) (b := fun p => f p.1 p.2)
    (i := (n, m)) (a := ⊤) (fun V j _ h => ?_) U.top
  obtain ⟨h1, h2⟩ := V.op_inj.1 h
  exact Prod.ext (num_inj.1 h1).symm (num_inj.1 h2).symm

theorem om_eq : (om : N 𝔹) = Fam num := rfl

/-- The function with graph `g i ↦ h i`. -/
noncomputable def Gr {I : Type} (g h : I → N 𝔹) : N 𝔹 := Fam fun i => op (g i) (h i)

theorem Gr_rel {I : Type} {g h : I → N 𝔹} (i : I) {U : Ult 𝔹} :
    Related U.E (U.q (Gr g h)) (U.q (g i)) (U.q (h i)) :=
  U.related_iff.2 (E_Fam (g := fun i => op (g i) (h i)) i)

theorem Gr_ind {I : Type} {g h : I → N 𝔹} {a : 𝔹} (R : ∀ U : Ult 𝔹, U.M → U.M → Prop)
    (hR : BD (α := Unit) (fun U v => ∀ x y, IsOrderedPair U.E (v ()) x y → R U x y))
    (H : ∀ (V : Ult 𝔹) i, V.T a → R V (V.q (g i)) (V.q (h i))) {U : Ult 𝔹} (ha : U.T a) :
    ∀ x y, Related U.E (U.q (Gr g h)) x y → R U x y := by
  rintro x y ⟨p, h1, h2⟩
  refine ball (fun U p => ∀ x y, IsOrderedPair U.E p x y → R U x y) hR ?_ ha p h2 x y h1
  intro V i hV _ x y hxy
  obtain ⟨x, rfl⟩ := V.q_surj x
  obtain ⟨y, rfl⟩ := V.q_surj y
  obtain ⟨e1, e2⟩ := V.op_inj.1 (V.isOp_iff.1 hxy)
  rw [← e1, ← e2]
  exact H V i hV

theorem Gr_fun {I : Type} {g h : I → N 𝔹} {a : 𝔹}
    (hg : ∀ (V : Ult 𝔹) i j, V.T a → V.q (g i) = V.q (g j) → i = j) {U : Ult 𝔹} (ha : U.T a) :
    IsFunctionOn U.E (U.q (Gr g h)) (U.q (Fam g)) := by
  constructor
  · refine ball (fun U p => ∃ x y, U.E x (U.q (Fam g)) ∧ IsOrderedPair U.E p x y) ?_ ?_ ha
    · unfold IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V i _ _
      exact ⟨_, _, E_Fam i, V.isOp_iff.2 rfl⟩
  · refine ball (fun U x => ∃! y, Related U.E (U.q (Gr g h)) x y) ?_ ?_ ha
    · unfold ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V i hV _
      refine ⟨V.q (h i), Gr_rel i, fun y hy => ?_⟩
      refine Gr_ind (fun U x y => x = U.q (g i) → y = U.q (h i)) ?_ ?_ hV _ _ hy rfl
      · unfold IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro W j hW e
        rw [hg W j i hW e]

theorem Gr_inj {I : Type} {g h : I → N 𝔹} {a : 𝔹} {t : N 𝔹}
    (hg : ∀ (V : Ult 𝔹) i j, V.T a → V.q (g i) = V.q (g j) → i = j)
    (hh : ∀ (V : Ult 𝔹) i j, V.T a → V.q (h i) = V.q (h j) → i = j)
    (ht : ∀ (V : Ult 𝔹) i, V.T a → V.E (V.q (h i)) (V.q t)) {U : Ult 𝔹} (ha : U.T a) :
    IsInjection U.E (U.q (Gr g h)) (U.q (Fam g)) (U.q t) := by
  refine ⟨Gr_fun hg ha, ?_, ?_⟩
  · refine Gr_ind (fun U _ y => U.E y (U.q t)) ?_ (fun V i hV => ht V i hV) ha
    unfold IsOrderedPair IsPair
    repeat' first
      | exact Tm.var _
      | exact Tm.const _
      | refine BD.mem ?_ ?_
      | refine BD.eq ?_ ?_
      | exact BD.cst _
      | refine BD.and ?_ ?_
      | refine BD.or ?_ ?_
      | refine BD.iff ?_ ?_
      | refine BD.not ?_
      | refine BD.imp ?_ ?_
      | (refine BD.all ?_; beta_reduce)
      | (refine BD.ex ?_; beta_reduce)
  · intro x x' y h1 h2
    refine Gr_ind (fun U x y => ∀ x', Related U.E (U.q (Gr g h)) x' y → x = x') ?_ ?_ ha x y h1 x' h2
    · unfold Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V i hV x' h3
      refine Gr_ind (fun U x' y => y = U.q (h i) → U.q (g i) = x') ?_ ?_ hV _ _ h3 rfl
      · unfold IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro W j hW e
        rw [hh W j i hW e]

/-- Boolean-valued functions `ℕ → ℕ`. -/
structure IsFn (f : ℕ → ℕ → 𝔹) : Prop where
  tot : ∀ n, (⨆ m, f n m) = ⊤
  uniq : ∀ (V : Ult 𝔹) n m m', V.T (f n m) → V.T (f n m') → m = m'

theorem fnN_ind {f : ℕ → ℕ → 𝔹} {a : 𝔹} (R : ∀ U : Ult 𝔹, U.M → U.M → Prop)
    (hR : BD (α := Unit) (fun U v => ∀ x y, IsOrderedPair U.E (v ()) x y → R U x y))
    (H : ∀ (V : Ult 𝔹) n m, V.T a → V.T (f n m) → R V (V.q (num n)) (V.q (num m)))
    {U : Ult 𝔹} (ha : U.T a) :
    ∀ x y, Related U.E (U.q (fnN f)) x y → R U x y := by
  rintro x y ⟨p, h1, h2⟩
  refine ball (fun U p => ∀ x y, IsOrderedPair U.E p x y → R U x y) hR ?_ ha p h2 x y h1
  rintro V ⟨n, m⟩ hV hf x y hxy
  obtain ⟨x, rfl⟩ := V.q_surj x
  obtain ⟨y, rfl⟩ := V.q_surj y
  obtain ⟨e1, e2⟩ := V.op_inj.1 (V.isOp_iff.1 hxy)
  rw [← e1, ← e2]
  exact H V n m hV hf

theorem baire_fnN {f : ℕ → ℕ → 𝔹} (hf : IsFn f) {U : Ult 𝔹} :
    IsBairePoint U.E (U.q om) (U.q (fnN f)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine ball (a := ⊤) (fun U p => ∃ x y, U.E x (U.q om) ∧ IsOrderedPair U.E p x y) ?_ ?_ U.top
    · unfold IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V i _ _
      exact ⟨_, _, V.E_num_om _, V.isOp_iff.2 rfl⟩
  · refine ball (a := ⊤) (fun U x => ∃! y, Related U.E (U.q (fnN f)) x y) ?_ ?_ U.top
    · unfold ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V n _ _
      obtain ⟨m, -, hm⟩ := bex (I := ℕ) (g := num) (b := fun _ => ⊤) (φ := f n)
        (fun U y => Related U.E (U.q (fnN f)) (U.q (num n)) y)
        (by
          unfold Related IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
        ) (fun W m hW => ⟨W.top, E_fnN.2 hW⟩) (U := V) (by rw [hf.tot]; exact V.top)
      refine ⟨m, hm, fun y hy => ?_⟩
      refine fnN_ind (a := ⊤) (fun U x y => ∀ m, x = U.q (num n) →
        Related U.E (U.q (fnN f)) (U.q (num n)) m → y = m) ?_ ?_ V.top _ _ hy m rfl hm
      · unfold Related IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro W k l _ h1 m e hm
        rw [num_inj] at e
        subst e
        refine fnN_ind (a := f k l) (fun U x y => x = U.q (num k) → U.q (num l) = y) ?_ ?_ h1 _ _ hm rfl
        · unfold IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
        · intro W' k' l' h2 h3 e
          rw [num_inj] at e
          subst e
          rw [hf.uniq W' _ _ _ h2 h3]
  · refine fnN_ind (a := ⊤) (fun U _ y => U.E y (U.q om)) ?_ (fun V n m _ _ => V.E_num_om m) U.top
    unfold IsOrderedPair IsPair
    repeat' first
      | exact Tm.var _
      | exact Tm.const _
      | refine BD.mem ?_ ?_
      | refine BD.eq ?_ ?_
      | exact BD.cst _
      | refine BD.and ?_ ?_
      | refine BD.or ?_ ?_
      | refine BD.iff ?_ ?_
      | refine BD.not ?_
      | refine BD.imp ?_ ?_
      | (refine BD.all ?_; beta_reduce)
      | (refine BD.ex ?_; beta_reduce)

end BV

/-! ### The combinatorial interface -/
namespace BV
open N
variable {𝔹 : Type} [CompleteBooleanAlgebra 𝔹]

noncomputable def domK (f g : ℕ → ℕ → 𝔹) (k : ℕ) : 𝔹 :=
  ⨅ p : {p : ℕ × ℕ × ℕ // k < p.1 ∧ p.2.2 < p.2.1}, (f p.1.1 p.1.2.1 ⊓ g p.1.1 p.1.2.2)ᶜ
/-- The value of `f ≤* g`. -/
noncomputable def dom (f g : ℕ → ℕ → 𝔹) : 𝔹 := ⨆ k, domK f g k

/-- What a complete Boolean algebra has to satisfy: `c` is an SFIP family without
pseudo-intersection indexed by `Θ`, every `Θ`-indexed family of functions is bounded, `y` is an
unbounded family and `x` a Q-set, both indexed by `K`, whose initial segments are images of `Θ`. -/
structure Alg (𝔹 : Type) [CompleteBooleanAlgebra 𝔹] (Θ K : Type) [LinearOrder K] where
  c : Θ → ℕ → 𝔹
  y : K → ℕ → ℕ → 𝔹
  x : K → ℕ → 𝔹
  i : Θ → K
  i_inj : Function.Injective i
  seg : ∀ ξ : K, ∃ s : Θ → K, ∀ η < ξ, ∃ θ, s θ = η
  y_fn : ∀ ξ, IsFn (y ξ)
  c_ne : ∀ θ θ', θ ≠ θ' → (⨅ n, (c θ n ⇨ c θ' n) ⊓ (c θ' n ⇨ c θ n)) = ⊥
  x_ne : ∀ ξ η, ξ ≠ η → (⨅ n, (x ξ n ⇨ x η n) ⊓ (x η n ⇨ x ξ n)) = ⊥
  y_ne : ∀ ξ η, ξ ≠ η → (⨅ p : ℕ × ℕ, (y ξ p.1 p.2 ⇨ y η p.1 p.2)) = ⊥
  bound : ∀ f : Θ → ℕ → ℕ → 𝔹, (∀ θ, IsFn (f θ)) → ∃ g, IsFn g ∧ ∀ θ, dom (f θ) g = ⊤
  unb : ∀ g, IsFn g → (⨅ ξ, dom (y ξ) g) = ⊥
  sfip : ∀ (T : Finset Θ) (k : ℕ), (⨆ n, ⨆ _ : k < n, ⨅ θ ∈ T, c θ n) = ⊤
  nopi : ∀ P : ℕ → 𝔹, (⨅ k, ⨆ n, ⨆ _ : k < n, P n) ⊓
    (⨅ θ, ⨆ k, ⨅ n, ⨅ _ : k < n, (P n ⇨ c θ n)) = ⊥
  qset : ∀ A : K → 𝔹, ∃ s : ℕ → K → 𝔹, (∀ ξ, (⨆ n, s n ξ) = A ξ) ∧
    ∀ n ξ, (s n ξ)ᶜ ≤ ⨆ m, ⨅ η, (s n η ⇨
      (⨅ i ∈ Finset.range m, (x ξ i ⇨ x η i) ⊓ (x η i ⇨ x ξ i))ᶜ)

theorem T_finset {I : Type*} (T : Finset I) (c : I → 𝔹) (U : Ult 𝔹) :
    U.T (⨅ i ∈ T, c i) ↔ ∀ i ∈ T, U.T (c i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using U.top
  | insert a T h ih => rw [Finset.iInf_insert, U.inf_iff, ih]; simp

theorem setN_ne {P Q : ℕ → 𝔹} (h : (⨅ n, (P n ⇨ Q n) ⊓ (Q n ⇨ P n)) = ⊥) (U : Ult 𝔹) :
    U.q (setN P) ≠ U.q (setN Q) := by
  intro e
  have := T_iInf (r := eqv (setN P) (setN Q)) (c := fun n => (P n ⇨ Q n) ⊓ (Q n ⇨ P n))
    (fun V n hV => by
      have e := V.q_eq.2 hV
      rw [V.inf_iff, V.himp_iff, V.himp_iff, ← E_setN, ← E_setN, e]
      exact ⟨id, id⟩) (U.q_eq.1 e)
  rw [h] at this
  exact U.bot this

theorem fnN_ne {f g : ℕ → ℕ → 𝔹} (h : (⨅ p : ℕ × ℕ, (f p.1 p.2 ⇨ g p.1 p.2)) = ⊥) (U : Ult 𝔹) :
    U.q (fnN f) ≠ U.q (fnN g) := by
  intro e
  have := T_iInf (r := eqv (fnN f) (fnN g)) (c := fun p : ℕ × ℕ => (f p.1 p.2 ⇨ g p.1 p.2))
    (fun V n hV => by
      have e := V.q_eq.2 hV
      rw [V.himp_iff, ← E_fnN, ← E_fnN, e]
      exact id) (U.q_eq.1 e)
  rw [h] at this
  exact U.bot this

theorem setN_sub {P : ℕ → 𝔹} {U : Ult 𝔹} : IsSubset U.E (U.q (setN P)) (U.q om) := by
  refine ball (a := ⊤) (fun U z => U.E z (U.q om)) ?_ (fun V n _ _ => V.E_num_om n) U.top
  repeat' first
    | exact Tm.var _
    | exact Tm.const _
    | refine BD.mem ?_ ?_
    | refine BD.eq ?_ ?_
    | exact BD.cst _
    | refine BD.and ?_ ?_
    | refine BD.or ?_ ?_
    | refine BD.iff ?_ ?_
    | refine BD.not ?_
    | refine BD.imp ?_ ?_
    | (refine BD.all ?_; beta_reduce)
    | (refine BD.ex ?_; beta_reduce)

/-- `dom` is eventual domination in the model. -/
theorem dom_T {f g : ℕ → ℕ → 𝔹} {U : Ult 𝔹} :
    U.T (dom f g) ↔ EventuallyLE U.E (U.q om) (U.q (fnN f)) (U.q (fnN g)) := by
  constructor
  · intro h
    refine bex (I := ℕ) (g := num) (b := fun _ => ⊤) (φ := domK f g)
      (fun U k => ∀ n, U.E n (U.q om) → U.E k n → ∀ a b, Related U.E (U.q (fnN f)) n a →
        Related U.E (U.q (fnN g)) n b → a = b ∨ U.E a b) ?_ ?_ h
    · unfold Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V k hk
      refine ⟨V.top, ?_⟩
      intro n _ hkn a b h1 h2
      refine fnN_ind (f := f) (fun U n a => U.E (U.q (num k)) n → ∀ b,
        Related U.E (U.q (fnN g)) n b → a = b ∨ U.E a b) ?_ ?_ hk n a h1 hkn b h2
      · unfold Related IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro W n a hW hf hkn b hb
        rw [E_num_num] at hkn
        refine fnN_ind (f := g) (a := domK f g k ⊓ f n a) (fun U n' b => n' = U.q (num n) →
          U.q (num a) = b ∨ U.E (U.q (num a)) b) ?_ ?_ (W.inf hW hf) _ b hb rfl
        · unfold IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
        · intro X n' b hX hg e
          rw [num_inj] at e
          subst e
          rw [num_inj, E_num_num]
          by_contra hc
          rw [X.inf_iff] at hX
          have := X.mono (iInf_le _ ⟨(n', a, b), hkn, by show b < a; omega⟩) hX.1
          exact X.compl_iff.1 this (X.inf hX.2 hg)
  · rintro ⟨k, hk, H⟩
    refine ball (a := ⊤) (fun U k => (∀ n, U.E n (U.q om) → U.E k n → ∀ a b,
      Related U.E (U.q (fnN f)) n a → Related U.E (U.q (fnN g)) n b → a = b ∨ U.E a b) →
      U.T (dom f g)) ?_ ?_ U.top k hk H
    · unfold Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V k _ _ H
      obtain ⟨r, hr⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => ∀ n, U.E n (U.q om) →
        U.E (U.q (num k)) n → ∀ a b,
        Related U.E (U.q (fnN f)) n a → Related U.E (U.q (fnN g)) n b → a = b ∨ U.E a b) (by
          unfold Related IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
        )
      refine V.mono (le_iSup (domK f g) k) (T_iInf (r := r) ?_ ((hr V).2 H))
      rintro W ⟨⟨n, a, b⟩, h1, h2⟩ hW
      rw [W.compl_iff, W.inf_iff]
      rintro ⟨h3, h4⟩
      change W.T (f n a) at h3
      change W.T (g n b) at h4
      have := (hr W).1 hW _ (W.E_num_om n) (E_num_num.2 h1) _ _ (E_fnN.2 h3) (E_fnN.2 h4)
      rw [num_inj, E_num_num] at this
      change b < a at h2
      omega

/-- An element of the model which is a function `ω → ω` with value `a` is named by some `IsFn`. -/
theorem toFn {G : N 𝔹} {a : 𝔹}
    (ha : ∀ V : Ult 𝔹, V.T a → IsBairePoint V.E (V.q om) (V.q G)) :
    ∃ g : ℕ → ℕ → 𝔹, IsFn g ∧ ∀ V : Ult 𝔹, V.T a → V.q G = V.q (fnN g) := by
  classical
  let g : ℕ → ℕ → 𝔹 := fun n m =>
    (a ⊓ N.mem (op (num n) (num m)) G) ⊔ (aᶜ ⊓ if m = 0 then ⊤ else ⊥)
  have g1 : ∀ (V : Ult 𝔹) n m, V.T a →
      (V.T (g n m) ↔ Related V.E (V.q G) (V.q (num n)) (V.q (num m))) := by
    intro V n m hV
    rw [V.related_iff, V.E_q]
    show V.T (_ ⊔ _) ↔ _
    rw [V.sup_iff, V.inf_iff, V.inf_iff, V.compl_iff]
    tauto
  have g2 : ∀ (V : Ult 𝔹) n m, ¬ V.T a → (V.T (g n m) ↔ m = 0) := by
    intro V n m hV
    show V.T (_ ⊔ _) ↔ _
    rw [V.sup_iff, V.inf_iff, V.inf_iff, V.compl_iff]
    by_cases hm : m = 0
    · simp [hm, hV, V.top]
    · simp [hm, hV, V.bot]
  have hg : IsFn g := by
    constructor
    · intro n
      refine eq_top_of_T fun V => ?_
      by_cases hV : V.T a
      · obtain ⟨⟨h1, h2⟩, h3⟩ := ha V hV
        obtain ⟨y, hy, -⟩ := h2 _ (V.E_num_om n)
        refine ball (a := a) (fun U y => Related U.E (U.q G) (U.q (num n)) y →
          U.T (⨆ m, g n m)) ?_ ?_ hV y (h3 _ _ hy) hy
        · unfold Related IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
        · intro W m hW _ h
          exact W.mono (le_iSup (g n) m) ((g1 W n m hW).2 h)
      · exact V.mono (le_iSup (g n) 0) ((g2 V n 0 hV).2 rfl)
    · intro V n m m' h h'
      by_cases hV : V.T a
      · rw [g1 V _ _ hV] at h h'
        obtain ⟨y, -, hy⟩ := (ha V hV).1.2 _ (V.E_num_om n)
        exact num_inj.1 ((hy _ h).trans (hy _ h').symm)
      · rw [g2 V _ _ hV] at h h'
        rw [h, h']
  refine ⟨g, hg, fun V hV => ?_⟩
  have key : ∀ x, V.E x (V.q om) → ∀ y, V.E y (V.q om) →
      (Related V.E (V.q G) x y ↔ Related V.E (V.q (fnN g)) x y) := by
    refine ball (a := a) (fun U x => ∀ y, U.E y (U.q om) →
      (Related U.E (U.q G) x y ↔ Related U.E (U.q (fnN g)) x y)) ?_ ?_ hV
    · unfold Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro W n hW _
      refine ball (a := a) (fun U y => 
        (Related U.E (U.q G) (U.q (num n)) y ↔ Related U.E (U.q (fnN g)) (U.q (num n)) y)) ?_ ?_ hW
      · unfold Related IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro X m hX _
        rw [E_fnN, g1 X n m hX]
  have pu : ∀ p p' x y, IsOrderedPair V.E p x y → IsOrderedPair V.E p' x y → p = p' := by
    intro p p' x y h h'
    obtain ⟨x, rfl⟩ := V.q_surj x
    obtain ⟨y, rfl⟩ := V.q_surj y
    rw [V.isOp_iff] at h h'
    rw [h, h']
  have B1 := ha V hV
  have B2 := baire_fnN hg (U := V)
  refine V.q_ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨x, y, hx, hxy⟩ := B1.1.1 p hp
    have hr : Related V.E (V.q G) x y := ⟨p, hxy, hp⟩
    obtain ⟨p', h1, h2⟩ := (key x hx y (B1.2 _ _ hr)).1 hr
    rwa [pu p p' x y hxy h1]
  · obtain ⟨x, y, hx, hxy⟩ := B2.1.1 p hp
    have hr : Related V.E (V.q (fnN g)) x y := ⟨p, hxy, hp⟩
    obtain ⟨p', h1, h2⟩ := (key x hx y (B2.2 _ _ hr)).2 hr
    rwa [pu p p' x y hxy h1]

/-- Restricting an injection. -/
theorem restr {U : Ult 𝔹} {h G G' t t' : U.M} (H : IsInjection U.E h G t)
    (h1 : IsSubset U.E G' G) (h2 : ∀ x y, U.E x G' → Related U.E h x y → U.E y t') :
    CardLE U.E G' t' := by
  obtain ⟨h, rfl⟩ := U.q_surj h
  obtain ⟨G', rfl⟩ := U.q_surj G'
  obtain ⟨φ, he, hφ⟩ := BD.one (𝔹 := 𝔹)
    (R := fun U p => ∃ x y, IsOrderedPair U.E p x y ∧ U.E x (U.q G')) (by
      unfold IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    )
  have key : ∀ x y, Related U.E (U.q (sep h φ)) x y ↔ Related U.E (U.q h) x y ∧ U.E x (U.q G') := by
    intro x y
    obtain ⟨x, rfl⟩ := U.q_surj x
    obtain ⟨y, rfl⟩ := U.q_surj y
    rw [U.related_iff, U.related_iff, U.E_sep he, hφ]
    refine and_congr_right fun _ => ⟨?_, fun hx => ⟨_, _, U.isOp_iff.2 rfl, hx⟩⟩
    rintro ⟨x', y', h3, h4⟩
    obtain ⟨x', rfl⟩ := U.q_surj x'
    obtain ⟨y', rfl⟩ := U.q_surj y'
    rw [U.isOp_iff, U.op_inj] at h3
    rwa [h3.1]
  refine ⟨U.q (sep h φ), ⟨fun p hp => ?_, fun x hx => ?_⟩, fun x y hxy => ?_, fun x x' y h3 h4 => ?_⟩
  · obtain ⟨p, rfl⟩ := U.q_surj p
    rw [U.E_sep he, hφ] at hp
    obtain ⟨-, x, y, h3, h4⟩ := hp
    exact ⟨x, y, h4, h3⟩
  · obtain ⟨y, h3, h4⟩ := H.1.2 x (h1 x hx)
    exact ⟨y, (key x y).2 ⟨h3, hx⟩, fun y' h5 => h4 y' ((key x y').1 h5).1⟩
  · obtain ⟨h3, h4⟩ := (key x y).1 hxy
    exact h2 x y h4 h3
  · exact H.2.2 x x' y ((key x y).1 h3).1 ((key x' y).1 h4).1

end BV

/-! ### The unbounded family -/
namespace BV
open N
variable {𝔹 : Type} [CompleteBooleanAlgebra 𝔹] {Θ K : Type} [LinearOrder K]
namespace Alg
variable (C : Alg 𝔹 Θ K)

noncomputable def B : N 𝔹 := Fam fun ξ => fnN (C.y ξ)
noncomputable def F : N 𝔹 := Fam fun θ => setN (C.c θ)
noncomputable def X : N 𝔹 := Fam fun ξ => setN (C.x ξ)

theorem y_inj (V : Ult 𝔹) (ξ η : K) (h : V.q (fnN (C.y ξ)) = V.q (fnN (C.y η))) : ξ = η := by
  by_contra hne
  exact fnN_ne (C.y_ne ξ η hne) V h
theorem c_inj (V : Ult 𝔹) (ξ η : Θ) (h : V.q (setN (C.c ξ)) = V.q (setN (C.c η))) : ξ = η := by
  by_contra hne
  exact setN_ne (C.c_ne ξ η hne) V h
theorem x_inj (V : Ult 𝔹) (ξ η : K) (h : V.q (setN (C.x ξ)) = V.q (setN (C.x η))) : ξ = η := by
  by_contra hne
  exact setN_ne (C.x_ne ξ η hne) V h

theorem unbounded_B (U : Ult 𝔹) : IsUnbounded U.E (U.q om) (U.q C.B) := by
  constructor
  · refine ball (a := ⊤) (fun U f => IsBairePoint U.E (U.q om) f) ?_ ?_ U.top
    · unfold IsBairePoint IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V ξ _ _
      exact baire_fnN (C.y_fn ξ)
  · rintro ⟨g, h1, h2⟩
    obtain ⟨G, rfl⟩ := U.q_surj g
    obtain ⟨a, ha⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => IsBairePoint U.E (U.q om) (U.q G) ∧
        ∀ f, U.E f (U.q C.B) → EventuallyLE U.E (U.q om) f (U.q G)) (by
      unfold EventuallyLE IsBairePoint IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
      )
    obtain ⟨g, hg, hgG⟩ := toFn fun V hV => ((ha V).1 hV).1
    have h3 : U.T (⨅ ξ, dom (C.y ξ) g) := by
      refine T_iInf (r := a) (fun V ξ hV => ?_) ((ha U).2 ⟨h1, h2⟩)
      rw [dom_T, ← hgG V hV]
      exact ((ha V).1 hV).2 _ (E_Fam (g := fun ξ => fnN (C.y ξ)) ξ)
    rw [C.unb g hg] at h3
    exact U.bot h3

theorem not_B_F (U : Ult 𝔹) : ¬ CardLE U.E (U.q C.B) (U.q C.F) := by
  classical
  rintro ⟨h, hh⟩
  obtain ⟨h, rfl⟩ := U.q_surj h
  obtain ⟨a, ha⟩ := BD.zero (𝔹 := 𝔹)
    (R := fun U => IsInjection U.E (U.q h) (U.q C.B) (U.q C.F)) (by
      unfold IsInjection IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    )
  let u : K → Θ → 𝔹 := fun ξ θ => a ⊓ N.mem (op (fnN (C.y ξ)) (setN (C.c θ))) h
  have hu : ∀ (V : Ult 𝔹) ξ θ, V.T (u ξ θ) ↔ V.T a ∧
      Related V.E (V.q h) (V.q (fnN (C.y ξ))) (V.q (setN (C.c θ))) := by
    intro V ξ θ
    rw [V.related_iff, V.E_q]
    exact V.inf_iff
  have hinj : ∀ (V : Ult 𝔹) ξ η θ, V.T (u ξ θ) → V.T (u η θ) → ξ = η := by
    intro V ξ η θ h1 h2
    rw [hu] at h1 h2
    exact C.y_inj V _ _ (((ha V).1 h1.1).2.2 _ _ _ h1.2 h2.2)
  let f : Θ → ℕ → ℕ → 𝔹 := fun θ n m =>
    (⨆ ξ, u ξ θ ⊓ C.y ξ n m) ⊔ ((⨆ ξ, u ξ θ)ᶜ ⊓ if m = 0 then ⊤ else ⊥)
  have f1 : ∀ (V : Ult 𝔹) ξ θ n m, V.T (u ξ θ) → V.T (C.y ξ n m) → V.T (f θ n m) := by
    intro V ξ θ n m h1 h2
    exact V.mono ((le_iSup (fun ξ => u ξ θ ⊓ C.y ξ n m) ξ).trans le_sup_left) (V.inf h1 h2)
  have f2 : ∀ (V : Ult 𝔹) θ n m, ¬ V.T (⨆ ξ, u ξ θ) → V.T (f θ n m) → m = 0 := by
    intro V θ n m h1 h2
    have h2 : V.T (_ ⊔ _) := h2
    rw [V.sup_iff, V.inf_iff] at h2
    rcases h2 with h2 | ⟨-, h2⟩
    · exact absurd (V.mono (iSup_mono fun ξ => inf_le_left) h2) h1
    · by_contra hm
      rw [if_neg hm] at h2
      exact V.bot h2
  have f3 : ∀ (V : Ult 𝔹) θ n m, V.T (⨆ ξ, u ξ θ) → V.T (f θ n m) → V.T (⨆ ξ, u ξ θ ⊓ C.y ξ n m) := by
    intro V θ n m h1 h2
    have h2 : V.T (_ ⊔ _) := h2
    rw [V.sup_iff, V.inf_iff, V.compl_iff] at h2
    tauto
  have hf : ∀ θ, IsFn (f θ) := by
    intro θ
    constructor
    · intro n
      refine eq_top_of_T fun V => ?_
      by_cases hV : V.T (⨆ ξ, u ξ θ)
      · refine V.mono ?_ hV
        refine iSup_le fun ξ => ?_
        rw [← inf_top_eq (u ξ θ), ← (C.y_fn ξ).tot n, inf_iSup_eq]
        exact iSup_mono fun m => le_of_T fun W hW => f1 W ξ θ n m (W.inf_iff.1 hW).1 (W.inf_iff.1 hW).2
      · refine V.mono (le_iSup (f θ n) 0) ?_
        show V.T (_ ⊔ _)
        rw [V.sup_iff, V.inf_iff, if_pos rfl]
        exact Or.inr ⟨V.compl_iff.2 hV, V.top⟩
    · intro V n m m' h1 h2
      by_cases hV : V.T (⨆ ξ, u ξ θ)
      · have h1 := f3 V θ n m hV h1
        have h2 := f3 V θ n m' hV h2
        by_contra hne
        refine V.compl_iff.1 (T_iSup (r := (⨆ ξ, u ξ θ ⊓ C.y ξ n m')ᶜ) ?_ h1) h2
        intro W ξ hW
        rw [W.compl_iff]
        intro h3
        refine W.compl_iff.1 (T_iSup (r := (u ξ θ ⊓ C.y ξ n m)ᶜ) ?_ h3) hW
        intro W' η hW'
        rw [W'.compl_iff]
        intro h4
        rw [W'.inf_iff] at hW' h4
        have := hinj W' _ _ _ hW'.1 h4.1
        subst this
        exact hne ((C.y_fn _).uniq W' _ _ _ h4.2 hW'.2)
      · rw [f2 V θ n m hV h1, f2 V θ n m' hV h2]
  obtain ⟨g, hg, hfg⟩ := C.bound f hf
  have h3 : U.T (⨅ ξ, dom (C.y ξ) g) := by
    refine T_iInf (r := a) (fun V ξ hV => ?_) ((ha U).2 hh)
    have hi := (ha V).1 hV
    obtain ⟨z, hz, -⟩ := hi.1.2 _ (E_Fam (g := fun ξ => fnN (C.y ξ)) ξ)
    refine ball (a := a) (fun U z => Related U.E (U.q h) (U.q (fnN (C.y ξ))) z →
      U.T (dom (C.y ξ) g)) ?_ ?_ hV z (hi.2.1 _ _ hz) hz
    · unfold Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro W θ hW _ hr
      have hur := (hu W ξ θ).2 ⟨hW, hr⟩
      have : u ξ θ ⊓ dom (f θ) g ≤ dom (C.y ξ) g := by
        unfold dom
        rw [inf_iSup_eq]
        refine iSup_mono fun k => le_iInf fun p => le_of_T fun W' hW' => ?_
        rw [W'.inf_iff] at hW'
        rw [W'.compl_iff, W'.inf_iff]
        rintro ⟨h4, h5⟩
        exact W'.compl_iff.1 (W'.mono (iInf_le _ p) hW'.2) (W'.inf (f1 W' ξ θ _ _ hW'.1 h4) h5)
      refine W.mono this (W.inf hur ?_)
      rw [hfg θ]; exact W.top
  rw [C.unb g hg] at h3
  exact U.bot h3

theorem min_B [WellFoundedLT K] (U : Ult 𝔹) (D : U.M) (hD : IsUnbounded U.E (U.q om) D) :
    CardLE U.E (U.q C.B) D := by
  classical
  obtain ⟨D, rfl⟩ := U.q_surj D
  have hex : ∀ (ξ : K) (ih : ∀ η < ξ, N 𝔹), Ext (fun z => N.mem z D ⊓
      ⨅ η : {η // η < ξ}, (eqv z (ih η.1 η.2))ᶜ) := fun ξ ih =>
    (ext_mem_left D).inf (Ext.iInf fun η => (ext_eqv_left _).compl)
  let d : K → N 𝔹 := (wellFounded_lt (α := K)).fix fun ξ ih => Classical.choose (full (hex ξ ih))
  let ψ : K → N 𝔹 → 𝔹 := fun ξ z => N.mem z D ⊓ ⨅ η : {η // η < ξ}, (eqv z (d η.1))ᶜ
  let e : K → 𝔹 := fun ξ => ⨆ z, ψ ξ z
  have hd : ∀ ξ, ψ ξ (d ξ) = e ξ := by
    intro ξ
    have h1 : d ξ = Classical.choose (full (hex ξ fun η _ => d η)) :=
      (wellFounded_lt (α := K)).fix_eq _ ξ
    have h2 := Classical.choose_spec (full (hex ξ fun η _ => d η))
    rw [← h1] at h2
    exact h2
  by_cases hU : U.T (⨅ ξ, e ξ)
  · have h1 : ∀ (V : Ult 𝔹) ξ, V.T (⨅ ξ, e ξ) → V.T (ψ ξ (d ξ)) := by
      intro V ξ hV
      rw [hd]; exact V.mono (iInf_le _ ξ) hV
    have h2 : ∀ (V : Ult 𝔹) ξ η, V.T (⨅ ξ, e ξ) → η < ξ → V.q (d ξ) ≠ V.q (d η) := by
      intro V ξ η hV hlt h3
      have h4 := (V.inf_iff.1 (h1 V ξ hV)).2
      exact V.compl_iff.1 (V.mono (iInf_le (fun η : {η // η < ξ} => (eqv (d ξ) (d η.1))ᶜ) ⟨η, hlt⟩) h4) (V.q_eq.1 h3)
    refine ⟨U.q (Gr (fun ξ => fnN (C.y ξ)) d), Gr_inj (a := ⨅ ξ, e ξ) (fun V i j _ h => C.y_inj V i j h)
      ?_ ?_ hU⟩
    · intro V ξ η hV h
      rcases lt_trichotomy ξ η with h3 | h3 | h3
      · exact absurd h.symm (h2 V _ _ hV h3)
      · exact h3
      · exact absurd h (h2 V _ _ hV h3)
    · intro V ξ hV
      exact (V.inf_iff.1 (h1 V ξ hV)).1
  · exfalso
    rw [← U.compl_iff, compl_iInf] at hU
    obtain ⟨β, hβ⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => ∃ g, IsBairePoint U.E (U.q om) g ∧
        ∀ f, U.E f (U.q D) → EventuallyLE U.E (U.q om) f g) (by
      unfold EventuallyLE IsBairePoint IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
      )
    obtain ⟨δ, hδ⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => ∀ f, U.E f (U.q D) →
        IsBairePoint U.E (U.q om) f) (by
      unfold IsBairePoint IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
      )
    have h3 : U.T (δ ⇨ β) := by
      refine T_iSup (fun V ξ hV => ?_) hU
      rw [V.himp_iff, hδ, hβ]
      intro hB
      obtain ⟨s, hs⟩ := C.seg ξ
      have hθ : ∀ θ, ∃ (a : 𝔹) (g : ℕ → ℕ → 𝔹), IsFn g ∧
          (∀ V : Ult 𝔹, V.T a ↔ IsBairePoint V.E (V.q om) (V.q (d (s θ)))) ∧
          ∀ V : Ult 𝔹, V.T a → V.q (d (s θ)) = V.q (fnN g) := by
        intro θ
        obtain ⟨a, ha⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => IsBairePoint U.E (U.q om) (U.q (d (s θ)))) (by
          unfold IsBairePoint IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
          )
        obtain ⟨g, hg, h⟩ := toFn fun V hV => (ha V).1 hV
        exact ⟨a, g, hg, ha, h⟩
      choose a f hf ha haf using hθ
      obtain ⟨g, hg, hfg⟩ := C.bound f hf
      refine ⟨V.q (fnN g), baire_fnN hg, fun z hz => ?_⟩
      obtain ⟨z, rfl⟩ := V.q_surj z
      obtain ⟨r, hr⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => IsBairePoint U.E (U.q om) (U.q z) →
          EventuallyLE U.E (U.q om) (U.q z) (U.q (fnN g))) (by
        unfold EventuallyLE IsBairePoint IsFunctionOn ExistsUnique Related IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
        )
      have h4 : ¬ V.T (ψ ξ z) := fun h => V.compl_iff.1 hV (V.mono (le_iSup (ψ ξ) z) h)
      have h5 : V.T (⨆ η : {η // η < ξ}, eqv z (d η.1)) := by
        by_contra h
        rw [← V.compl_iff, compl_iSup] at h
        exact h4 (V.inf hz h)
      refine (hr V).1 (T_iSup (fun W η hW => ?_) h5) (hB _ hz)
      rw [hr]
      intro hb
      obtain ⟨θ, hθ⟩ := hs η.1 η.2
      rw [W.q_eq.2 hW, ← hθ] at hb ⊢
      rw [haf θ W ((ha θ W).2 hb), ← dom_T, hfg θ]
      exact W.top
    rw [U.himp_iff, hδ, hβ] at h3
    exact hD.2 (h3 hD.1)

end Alg
end BV

/-! ### The small family and the Q-set -/
namespace BV
open N
variable {𝔹 : Type} [CompleteBooleanAlgebra 𝔹] {Θ K : Type} [LinearOrder K]
namespace Alg
variable (C : Alg 𝔹 Θ K)

theorem F_le_B (U : Ult 𝔹) : CardLE U.E (U.q C.F) (U.q C.B) :=
  ⟨_, Gr_inj (a := ⊤) (h := fun θ => fnN (C.y (C.i θ))) (fun V i j _ h => C.c_inj V i j h)
    (fun V _ _ _ h => C.i_inj (C.y_inj V _ _ h))
    (fun _ θ _ => E_Fam (g := fun ξ => fnN (C.y ξ)) (C.i θ)) U.top⟩

theorem B_le_X (U : Ult 𝔹) : CardLE U.E (U.q C.B) (U.q C.X) :=
  ⟨_, Gr_inj (a := ⊤) (h := fun ξ => setN (C.x ξ)) (fun V i j _ h => C.y_inj V i j h)
    (fun V i j _ h => C.x_inj V i j h)
    (fun _ ξ _ => E_Fam (g := fun ξ => setN (C.x ξ)) ξ) U.top⟩

/-- Finite subfamilies of `F`, by induction on the size. -/
theorem sfip_aux (n : ℕ) : ∀ (T : Finset Θ) (U : Ult 𝔹) (G k : U.M), U.E k (U.q om) →
    IsSubset U.E G (U.q C.F) → CardLE U.E G (U.q (num n)) →
    ∃ j, U.E j (U.q om) ∧ U.E k j ∧ U.E j (U.q (setN fun j => ⨅ θ ∈ T, C.c θ j)) ∧
      ∀ A, U.E A G → U.E j A := by
  classical
  induction n with
  | zero =>
    intro T U G k hk hG hle
    obtain ⟨h, h1, h2, h3⟩ := hle
    have hemp : ∀ A, ¬ U.E A G := by
      intro A hA
      obtain ⟨y, hy, -⟩ := h1.2 A hA
      exact U.E_empty (h2 _ _ hy)
    obtain ⟨j, h4, h5, h6⟩ := ball (a := ⊤) (fun U k => ∃ j, U.E j (U.q om) ∧ U.E k j ∧
        U.E j (U.q (setN fun j => ⨅ θ ∈ T, C.c θ j))) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) (by
      intro V k _ _
      refine bex (I := ℕ) (g := num) (b := fun _ => ⊤) (φ := fun j => ⨆ _ : k < j, ⨅ θ ∈ T, C.c θ j)
        (fun U j => U.E (U.q (num k)) j ∧ U.E j (U.q (setN fun j => ⨅ θ ∈ T, C.c θ j)))
        (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_ (by rw [C.sfip T k]; exact V.top)
      intro W j hj
      by_cases hkj : k < j
      · refine ⟨W.top, E_num_num.2 hkj, E_setN.2 ?_⟩
        simpa [hkj] using hj
      · simp only [hkj, iSup_false] at hj
        exact absurd hj W.bot) U.top k hk
    exact ⟨j, h4, h5, h6, fun A hA => absurd hA (hemp A)⟩
  | succ n ih =>
    intro T U G k hk hG hle
    obtain ⟨h, hh⟩ := hle
    by_cases hA : ∃ A, U.E A G ∧ Related U.E h A (U.q (num n))
    · obtain ⟨A, hA, hAn⟩ := hA
      refine ball (a := ⊤) (fun U A => ∀ G k h, U.E k (U.q om) → IsSubset U.E G (U.q C.F) →
        IsInjection U.E h G (U.q (num (n + 1))) → U.E A G → Related U.E h A (U.q (num n)) →
        ∃ j, U.E j (U.q om) ∧ U.E k j ∧ U.E j (U.q (setN fun j => ⨅ θ ∈ T, C.c θ j)) ∧
          ∀ A, U.E A G → U.E j A) ?_ ?_ U.top A (hG A hA) G k h hk hG hh hA hAn
      · unfold IsInjection IsFunctionOn ExistsUnique IsSubset Related IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro V θ _ _ G k h hk hG hh hA hAn
        obtain ⟨G, rfl⟩ := V.q_surj G
        have hs : ∀ z, V.E z (V.q (sep G fun z => (eqv z (setN (C.c θ)))ᶜ)) ↔
            V.E z (V.q G) ∧ z ≠ V.q (setN (C.c θ)) := by
          intro z
          obtain ⟨z, rfl⟩ := V.q_surj z
          rw [V.E_sep (ext_eqv_left _).compl, V.compl_iff, Ne, V.q_eq]
        obtain ⟨j, h1, h2, h3, h4⟩ := ih (insert θ T) V _ k hk (fun z hz => hG z ((hs z).1 hz).1)
          (restr hh (fun z hz => ((hs z).1 hz).1) (t' := V.q (num n)) (by
            intro x y hx hxy
            have h5 : V.E y (V.q (succ (num n))) := hh.2.1 _ _ hxy
            rw [V.E_succ] at h5
            rcases h5 with h5 | rfl
            · exact h5
            · exact absurd (hh.2.2 _ _ _ hxy hAn) ((hs x).1 hx).2))
        have h6 : ∀ j, V.E j (V.q om) → V.E j (V.q (setN fun j => ⨅ θ' ∈ insert θ T, C.c θ' j)) →
            V.E j (V.q (setN fun j => ⨅ θ ∈ T, C.c θ j)) ∧ V.E j (V.q (setN (C.c θ))) := by
          refine ball (a := ⊤) (fun U j => U.E j (U.q (setN fun j => ⨅ θ' ∈ insert θ T, C.c θ' j)) →
            U.E j (U.q (setN fun j => ⨅ θ ∈ T, C.c θ j)) ∧ U.E j (U.q (setN (C.c θ)))) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce)))
            ?_ V.top
          intro W j _ _ h7
          rw [E_setN, T_finset] at h7
          rw [E_setN, E_setN, T_finset]
          exact ⟨fun i hi => h7 i (Finset.mem_insert_of_mem hi), h7 θ (Finset.mem_insert_self _ _)⟩
        refine ⟨j, h1, h2, (h6 j h1 h3).1, fun A hA => ?_⟩
        by_cases hAθ : A = V.q (setN (C.c θ))
        · rw [hAθ]; exact (h6 j h1 h3).2
        · exact h4 A ((hs A).2 ⟨hA, hAθ⟩)
    · push Not at hA
      refine ih T U G k hk hG (restr hh (fun z hz => hz) ?_)
      intro x y hx hxy
      have h5 : U.E y (U.q (succ (num n))) := hh.2.1 _ _ hxy
      rw [U.E_succ] at h5
      rcases h5 with h5 | rfl
      · exact h5
      · exact absurd hxy (hA x hx)

theorem sfip_F (U : Ult 𝔹) : HasSFIP U.E (U.q om) (U.q C.F) := by
  constructor
  · refine ball (a := ⊤) (fun U A => IsSubset U.E A (U.q om)) ?_ (fun V θ _ _ => setN_sub) U.top
    unfold IsSubset
    repeat' first
      | exact Tm.var _
      | exact Tm.const _
      | refine BD.mem ?_ ?_
      | refine BD.eq ?_ ?_
      | exact BD.cst _
      | refine BD.and ?_ ?_
      | refine BD.or ?_ ?_
      | refine BD.iff ?_ ?_
      | refine BD.not ?_
      | refine BD.imp ?_ ?_
      | (refine BD.all ?_; beta_reduce)
      | (refine BD.ex ?_; beta_reduce)
  · rintro G hG ⟨n, hn, hle⟩ k hk
    refine ball (a := ⊤) (fun U n => ∀ G k, U.E k (U.q om) → IsSubset U.E G (U.q C.F) →
      CardLE U.E G n → ∃ j, U.E j (U.q om) ∧ U.E k j ∧ ∀ A, U.E A G → U.E j A) ?_ ?_ U.top
      n hn G k hk hG hle
    · unfold CardLE IsInjection IsFunctionOn ExistsUnique IsSubset Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    · intro V n _ _ G k hk hG hle
      obtain ⟨j, h1, h2, -, h4⟩ := C.sfip_aux n ∅ V G k hk hG hle
      exact ⟨j, h1, h2, h4⟩

theorem nopi_F (U : Ult 𝔹) : ¬ HasPseudoIntersection U.E (U.q om) (U.q C.F) := by
  rintro ⟨P, h1, h2, h3⟩
  obtain ⟨P, rfl⟩ := U.q_surj P
  obtain ⟨a, ha⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => IsSubset U.E (U.q P) (U.q om) ∧
      ¬ IsFiniteIn U.E (U.q om) (U.q P) ∧ ∀ A, U.E A (U.q C.F) → ∃ k, U.E k (U.q om) ∧
        ∀ n, U.E n (U.q P) → U.E k n → U.E n A) (by
    unfold IsFiniteIn CardLE IsInjection IsFunctionOn ExistsUnique IsSubset Related IsOrderedPair IsPair
    repeat' first
      | exact Tm.var _
      | exact Tm.const _
      | refine BD.mem ?_ ?_
      | refine BD.eq ?_ ?_
      | exact BD.cst _
      | refine BD.and ?_ ?_
      | refine BD.or ?_ ?_
      | refine BD.iff ?_ ?_
      | refine BD.not ?_
      | refine BD.imp ?_ ?_
      | (refine BD.all ?_; beta_reduce)
      | (refine BD.ex ?_; beta_reduce)
    )
  have hU := (ha U).2 ⟨h1, h2, h3⟩
  have := C.nopi fun n => N.mem (num n) P
  refine U.bot (this ▸ U.inf ?_ ?_)
  · refine T_iInf (r := a) (fun V k hV => ?_) hU
    obtain ⟨h1, h2, -⟩ := (ha V).1 hV
    by_contra hc
    refine h2 ⟨V.q (num (k + 1)), V.E_num_om _, ?_⟩
    have hsub : ∀ n, V.E n (V.q om) → V.E n (V.q P) → V.E n (V.q (num (k + 1))) := by
      refine ball (a := (⨆ n, ⨆ _ : k < n, N.mem (num n) P)ᶜ)
        (fun U n => U.E n (U.q P) → U.E n (U.q (num (k + 1)))) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_ (V.compl_iff.2 hc)
      intro W n hW _ hn
      rw [E_num_num]
      by_contra hkn
      refine W.compl_iff.1 hW (W.mono ?_ hn)
      exact le_iSup₂_of_le n (by omega) le_rfl
    refine restr (Gr_inj (a := ⊤) (g := num) (h := num) (t := om) (fun W i j _ h => num_inj.1 h)
      (fun W i j _ h => num_inj.1 h) (fun W i _ => W.E_num_om i) V.top) h1 ?_
    intro x y hx hxy
    have : x = y := Gr_ind (a := ⊤) (fun U x y => x = y) (by
      unfold IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
      ) (fun W i _ => rfl) V.top x y hxy
    subst this
    exact hsub x (h1 x hx) hx
  · refine T_iInf (r := a) (fun V θ hV => ?_) hU
    obtain ⟨-, -, h3⟩ := (ha V).1 hV
    obtain ⟨k, hk, h4⟩ := h3 _ (E_Fam (g := fun θ => setN (C.c θ)) θ)
    refine ball (a := ⊤) (fun U k => (∀ n, U.E n (U.q P) → U.E k n → U.E n (U.q (setN (C.c θ)))) →
      U.T (⨆ k, ⨅ n, ⨅ _ : k < n, (N.mem (num n) P ⇨ C.c θ n))) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_ V.top k hk h4
    intro W k _ _ h5
    obtain ⟨r, hr⟩ := BD.zero (𝔹 := 𝔹) (R := fun U => ∀ n, U.E n (U.q P) → U.E (U.q (num k)) n →
      U.E n (U.q (setN (C.c θ)))) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce)))
    refine W.mono (le_iSup (fun k => ⨅ n, ⨅ _ : k < n, (N.mem (num n) P ⇨ C.c θ n)) k) ?_
    refine W.mono (le_iInf₂ fun n hn => le_of_T fun W' hW' => ?_) ((hr W).2 h5)
    rw [W'.himp_iff]
    intro h6
    exact E_setN.1 ((hr W').1 hW' _ h6 (E_num_num.2 hn))

theorem qset_X (U : Ult 𝔹) : IsQSet U.E (U.q om) (U.q C.X) := by
  constructor
  · refine ball (a := ⊤) (fun U A => IsSubset U.E A (U.q om)) ?_ (fun V θ _ _ => setN_sub) U.top
    unfold IsSubset
    repeat' first
      | exact Tm.var _
      | exact Tm.const _
      | refine BD.mem ?_ ?_
      | refine BD.eq ?_ ?_
      | exact BD.cst _
      | refine BD.and ?_ ?_
      | refine BD.or ?_ ?_
      | refine BD.iff ?_ ?_
      | refine BD.not ?_
      | refine BD.imp ?_ ?_
      | (refine BD.all ?_; beta_reduce)
      | (refine BD.ex ?_; beta_reduce)
  intro A hA
  obtain ⟨A, rfl⟩ := U.q_surj A
  obtain ⟨s, hs1, hs2⟩ := C.qset fun ξ => N.mem (setN (C.x ξ)) A
  let S : ℕ → N 𝔹 := fun n => N.mk K (fun ξ => setN (C.x ξ)) (s n)
  have hS : ∀ (V : Ult 𝔹) n ξ, V.E (V.q (setN (C.x ξ))) (V.q (S n)) ↔ V.T (s n ξ) := by
    intro V n ξ
    exact E_mk (g := fun ξ => setN (C.x ξ)) (b := s n) (a := ⊤)
      (fun W j _ h => (C.x_inj W _ _ h).symm) V.top
  have hcl : ∀ n D, Related U.E (U.q (Gr num S)) n D →
      IsRelativelyClosed U.E (U.q om) (U.q C.X) D := by
    refine Gr_ind (a := ⊤) (fun U _ D => IsRelativelyClosed U.E (U.q om) (U.q C.X) D) ?_ ?_ U.top
    · unfold IsRelativelyClosed IsSubset IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    intro V n _
    constructor
    · refine ball (a := ⊤) (fun U z => U.E z (U.q C.X)) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_ V.top
      intro W ξ _ _
      exact E_Fam (g := fun ξ => setN (C.x ξ)) ξ
    · refine ball (a := ⊤) (fun U x => ¬ U.E x (U.q (S n)) → ∃ m, U.E m (U.q om) ∧
        ∀ y, U.E y (U.q (S n)) → ¬ ∀ i, U.E i m → (U.E i x ↔ U.E i y)) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_ V.top
      intro W ξ _ _ hξ
      rw [hS, ← W.compl_iff] at hξ
      refine bex (I := ℕ) (g := num) (b := fun _ => ⊤) (fun U m => ∀ y, U.E y (U.q (S n)) →
        ¬ ∀ i, U.E i m → (U.E i (U.q (setN (C.x ξ))) ↔ U.E i y)) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_
        (W.mono (hs2 n ξ) hξ)
      intro W m hm
      refine ⟨W.top, ?_⟩
      refine ball (fun U y => ¬ ∀ i, U.E i (U.q (num m)) →
        (U.E i (U.q (setN (C.x ξ))) ↔ U.E i y)) (by (repeat' first | exact Tm.var _ | exact Tm.const _ | refine BD.mem ?_ ?_ | refine BD.eq ?_ ?_ | exact BD.cst _ | refine BD.and ?_ ?_ | refine BD.or ?_ ?_ | refine BD.iff ?_ ?_ | refine BD.not ?_ | refine BD.imp ?_ ?_ | (refine BD.all ?_; beta_reduce) | (refine BD.ex ?_; beta_reduce))) ?_ hm
      intro W η hW hη hc
      have h1 := W.mono (iInf_le _ η) hW
      rw [W.himp_iff, W.compl_iff, T_finset] at h1
      refine h1 hη fun i hi => ?_
      have := hc _ (E_num_num.2 (Finset.mem_range.1 hi))
      rw [E_setN, E_setN] at this
      rw [W.inf_iff, W.himp_iff, W.himp_iff]
      exact ⟨this.1, this.2⟩
  have h1 : ∀ x, U.E x (U.q C.X) → (U.E x (U.q A) ↔
      ∃ n D, Related U.E (U.q (Gr num S)) n D ∧ U.E x D) := by
    refine ball (a := ⊤) (fun U x => (U.E x (U.q A) ↔
      ∃ n D, Related U.E (U.q (Gr num S)) n D ∧ U.E x D)) ?_ ?_ U.top
    · unfold Related IsOrderedPair IsPair
      repeat' first
        | exact Tm.var _
        | exact Tm.const _
        | refine BD.mem ?_ ?_
        | refine BD.eq ?_ ?_
        | exact BD.cst _
        | refine BD.and ?_ ?_
        | refine BD.or ?_ ?_
        | refine BD.iff ?_ ?_
        | refine BD.not ?_
        | refine BD.imp ?_ ?_
        | (refine BD.all ?_; beta_reduce)
        | (refine BD.ex ?_; beta_reduce)
    intro V ξ _ _
    constructor
    · intro h
      obtain ⟨n, -, D, h2, h3⟩ := bex (I := ℕ) (g := num) (b := fun _ => ⊤) (φ := fun n => s n ξ)
        (fun U n => ∃ D, Related U.E (U.q (Gr num S)) n D ∧ U.E (U.q (setN (C.x ξ))) D) (by
          unfold Related IsOrderedPair IsPair
          repeat' first
            | exact Tm.var _
            | exact Tm.const _
            | refine BD.mem ?_ ?_
            | refine BD.eq ?_ ?_
            | exact BD.cst _
            | refine BD.and ?_ ?_
            | refine BD.or ?_ ?_
            | refine BD.iff ?_ ?_
            | refine BD.not ?_
            | refine BD.imp ?_ ?_
            | (refine BD.all ?_; beta_reduce)
            | (refine BD.ex ?_; beta_reduce)
        ) (fun W n hn => ⟨W.top, _, Gr_rel n, (hS W n ξ).2 hn⟩) (U := V)
        (by rw [hs1 ξ]; exact h)
      exact ⟨n, D, h2, h3⟩
    · rintro ⟨n, D, h2, h3⟩
      refine Gr_ind (a := ⊤) (fun U _ D => U.E (U.q (setN (C.x ξ))) D →
        U.E (U.q (setN (C.x ξ))) (U.q A)) ?_ ?_ V.top n D h2 h3
      · unfold IsOrderedPair IsPair
        repeat' first
          | exact Tm.var _
          | exact Tm.const _
          | refine BD.mem ?_ ?_
          | refine BD.eq ?_ ?_
          | exact BD.cst _
          | refine BD.and ?_ ?_
          | refine BD.or ?_ ?_
          | refine BD.iff ?_ ?_
          | refine BD.not ?_
          | refine BD.imp ?_ ?_
          | (refine BD.all ?_; beta_reduce)
          | (refine BD.ex ?_; beta_reduce)
      · intro W n _ h4
        rw [hS] at h4
        have := W.mono (le_iSup (fun n => s n ξ) n) h4
        rw [hs1 ξ] at this
        exact this
  refine ⟨U.q (Gr num S), Gr_fun (a := ⊤) (g := num) (fun W i j _ h => num_inj.1 h) U.top, hcl,
    fun x => ⟨fun hx => (h1 x (hA x hx)).1 hx, ?_⟩⟩
  rintro ⟨n, D, h2, h3⟩
  exact (h1 x ((hcl n D h2).1 x h3)).2 ⟨n, D, h2, h3⟩

end Alg

/-- The model exists as soon as some complete Boolean algebra carries the four families. -/
theorem main_of_alg {𝔹 : Type} [CompleteBooleanAlgebra 𝔹] [Nontrivial 𝔹] {Θ K : Type}
    [LinearOrder K] [WellFoundedLT K] (C : Alg 𝔹 Θ K) :
    type_of% @OMA.S_mo_301240_c2.main := by
  obtain ⟨U, -⟩ := exists_ult (𝔹 := 𝔹) (a := ⊤) top_ne_bot
  haveI : Infinite U.M := Infinite.of_injective (fun n : ℕ => U.q (num n : N 𝔹))
    fun m n h => num_inj.1 h
  obtain ⟨M, E, h1, h2⟩ := transfer U.E U.modelsZF ⟨⟨U.extensionality, U.emptySet, U.pairing,
    U.union, U.powerSet, U.infinity, U.foundation⟩, U.choice, U.q om, U.q C.B, U.isOmega_om,
    C.unbounded_B U, fun D hD => C.min_B U D hD,
    ⟨U.q C.F, C.sfip_F U, C.nopi_F U, C.F_le_B U, C.not_B_F U⟩, U.q C.X, C.qset_X U, C.B_le_X U⟩
  exact ⟨M, E, h1, h2.2.1, h2.2.2⟩

end BV
namespace QB
open Filter Set

section Gen
variable {P : Type}

structure Fl (r : P → P → Prop) (G : Set P) : Prop where
  val : ∀ p ∈ G, r p p
  up : ∀ p ∈ G, ∀ q, r p q → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ s ∈ G, r s p ∧ r s q

def Dn (r : P → P → Prop) (D : Set P) : Prop := ∀ p, r p p → ∃ q ∈ D, r q p

structure PO (r : P → P → Prop) : Prop where
  tr : ∀ {a b c}, r a b → r b c → r a c
  l : ∀ {a b}, r a b → r a a
  r' : ∀ {a b}, r a b → r b b

def ae (r : P → P → Prop) : Filter (Set P) where
  sets := {S | ∃ D : ℕ → Set P, (∀ n, Dn r (D n)) ∧
    ∀ G, Fl r G → (∀ n, ∃ p ∈ G, p ∈ D n) → G ∈ S}
  univ_sets := ⟨fun _ => univ, fun _ p hp => ⟨p, trivial, hp⟩, fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro S T ⟨D, h1, h2⟩ hST
    exact ⟨D, h1, fun G h h' => hST (h2 G h h')⟩
  inter_sets := by
    rintro S T ⟨D, h1, h2⟩ ⟨D', h1', h2'⟩
    refine ⟨fun n => if n % 2 = 0 then D (n / 2) else D' (n / 2), fun n => ?_, fun G h h' => ⟨?_, ?_⟩⟩
    · dsimp only; split_ifs
      · exact h1 _
      · exact h1' _
    · refine h2 G h fun n => ?_
      obtain ⟨p, hp, hq⟩ := h' (2 * n)
      refine ⟨p, hp, ?_⟩
      simpa using hq
    · refine h2' G h fun n => ?_
      obtain ⟨p, hp, hq⟩ := h' (2 * n + 1)
      refine ⟨p, hp, ?_⟩
      have e1 : (2 * n + 1) % 2 = 1 := by omega
      have e2 : (2 * n + 1) / 2 = n := by omega
      simpa [e1, e2] using hq

theorem ae_of_dn {r : P → P → Prop} {D : Set P} (h : Dn r D) :
    ∀ᶠ G in ae r, ∃ p ∈ G, p ∈ D :=
  ⟨fun _ => D, fun _ => h, fun _ _ h' => h' 0⟩

theorem ae_fl {r : P → P → Prop} : ∀ᶠ G in ae r, Fl r G :=
  ⟨fun _ => univ, fun _ p hp => ⟨p, trivial, hp⟩, fun _ h _ => h⟩

instance (r : P → P → Prop) : CountableInterFilter (ae r) := by
  refine ⟨fun S hS h => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  have h' : ∀ n, ∃ D : ℕ → Set P, (∀ n, Dn r (D n)) ∧
    ∀ G, Fl r G → (∀ n, ∃ p ∈ G, p ∈ D n) → G ∈ f n := fun n => h _ ⟨n, rfl⟩
  choose D h1 h2 using h'
  refine ⟨fun n => D n.unpair.1 n.unpair.2, fun n => h1 _ _, fun G hG hh => ?_⟩
  rintro _ ⟨n, rfl⟩
  exact h2 n G hG fun m => by simpa using hh (Nat.pair n m)

/-- Rasiowa-Sikorski. -/
theorem rs {r : P → P → Prop} (hr : PO r) {φ : Set P → Prop} (h : ∀ᶠ G in ae r, φ G) {p : P}
    (hp : r p p) : ∃ G, Fl r G ∧ p ∈ G ∧ φ G := by
  obtain ⟨D, h1, h2⟩ := h
  have step : ∀ (n : ℕ) (q : {q // r q q}), ∃ s : {q // r q q}, s.1 ∈ D n ∧ r s.1 q.1 := by
    intro n q
    obtain ⟨s, hs, hs'⟩ := h1 n q.1 q.2
    exact ⟨⟨s, hr.l hs'⟩, hs, hs'⟩
  choose f hf1 hf2 using step
  let g : ℕ → {q // r q q} := fun n => Nat.rec ⟨p, hp⟩ (fun n q => f n q) n
  have g1 : ∀ n, r (g (n + 1)).1 (g n).1 := fun n => hf2 n _
  have g2 : ∀ n m, n ≤ m → r (g m).1 (g n).1 := by
    intro n m hnm
    induction hnm with
    | refl => exact (g n).2
    | step _ ih => exact hr.tr (g1 _) ih
  have hF : Fl r {q | ∃ n, r (g n).1 q} := by
    refine ⟨fun q ⟨n, hn⟩ => hr.r' hn, fun q ⟨n, hn⟩ s hs => ⟨n, hr.tr hn hs⟩, ?_⟩
    rintro q ⟨n, hn⟩ s ⟨m, hm⟩
    exact ⟨(g (max n m)).1, ⟨_, (g (max n m)).2⟩, hr.tr (g2 _ _ (le_max_left _ _)) hn,
      hr.tr (g2 _ _ (le_max_right _ _)) hm⟩
  exact ⟨_, hF, ⟨0, hp⟩, h2 _ hF fun n => ⟨(g (n + 1)).1, ⟨n + 1, (g (n + 1)).2⟩, hf1 n _⟩⟩

def frc (r : P → P → Prop) (p : P) (φ : Set P → Prop) : Prop := ∀ᶠ G in ae r, p ∈ G → φ G

theorem frc.mono {r : P → P → Prop} {p q : P} {φ : Set P → Prop} (h : frc r p φ) (hq : r q p) :
    frc r q φ := by
  filter_upwards [h, ae_fl] with G h1 h2 h3 using h1 (h2.up _ h3 _ hq)

theorem frc.mono' {r : P → P → Prop} {p : P} {φ ψ : Set P → Prop} (h : frc r p φ)
    (hq : ∀ G, φ G → ψ G) : frc r p ψ := by
  filter_upwards [h] with G h1 h2 using hq _ (h1 h2)

def Cmp (r : P → P → Prop) (p q : P) : Prop := ∃ s, r s p ∧ r s q

theorem Fl.cmp {r : P → P → Prop} {G : Set P} (h : Fl r G) {p q : P} (hp : p ∈ G) (hq : q ∈ G) :
    Cmp r p q := by
  obtain ⟨s, -, h⟩ := h.dir p hp q hq
  exact ⟨s, h⟩

def CC (r : P → P → Prop) : Prop := ∀ A : Set P, (∀ p ∈ A, r p p) →
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Cmp r p q) → A.Countable

structure Po (r : P → P → Prop) : Prop extends PO r where
  cc : CC r

variable {r : P → P → Prop} (hr : Po r)
include hr

/-- Every set of conditions has a countable subset met by almost every filter that meets it. -/
theorem pre (S : Set P) : ∃ S0 ⊆ S, S0.Countable ∧ ∀ᶠ G in ae r, (∃ p ∈ S, p ∈ G) → ∃ a ∈ S0, a ∈ G := by
  let 𝒜 : Set (Set P) := {A | (∀ a ∈ A, r a a ∧ ∃ p ∈ S, r a p) ∧
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Cmp r p q)}
  obtain ⟨A, hA⟩ : ∃ A, Maximal (· ∈ 𝒜) A := by
    refine zorn_subset 𝒜 fun c hc hch => ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · rintro a ⟨s, hs, ha⟩; exact (hc hs).1 a ha
    · rintro p ⟨s, hs, hp⟩ q ⟨t, ht, hq⟩ hne
      rcases hch.total hs ht with h | h
      · exact (hc ht).2 p (h hp) q hq hne
      · exact (hc hs).2 p hp q (h hq) hne
  have hc : A.Countable := hr.cc A (fun a ha => (hA.1.1 a ha).1) hA.1.2
  choose! f hf using fun a ha => (hA.1.1 a ha).2
  refine ⟨f '' A, ?_, hc.image f, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩; exact (hf a ha).1
  have hD : Dn r {q | (∃ a ∈ A, r q a) ∨ ∀ p ∈ S, ¬ Cmp r q p} := by
    intro p hp
    by_cases h : ∀ s ∈ S, ¬ Cmp r p s
    · exact ⟨p, Or.inr h, hp⟩
    push Not at h
    obtain ⟨s, hs, u, hu1, hu2⟩ := h
    have : ∃ a ∈ A, Cmp r u a := by
      by_contra hcon
      push Not at hcon
      have hin : insert u A ∈ 𝒜 := by
        refine ⟨?_, ?_⟩
        · rintro a (rfl | ha)
          · exact ⟨hr.l hu1, s, hs, hu2⟩
          · exact hA.1.1 a ha
        · rintro p (rfl | hp) q (rfl | hq) hne
          · exact absurd rfl hne
          · exact hcon q hq
          · rintro ⟨v, h1, h2⟩; exact hcon p hp ⟨v, h2, h1⟩
          · exact hA.1.2 p hp q hq hne
      have huA : u ∈ A := hA.2 hin (subset_insert _ _) (mem_insert _ _)
      exact hcon u huA ⟨u, hr.l hu1, hr.l hu1⟩
    obtain ⟨a, ha, v, hv1, hv2⟩ := this
    exact ⟨v, Or.inl ⟨a, ha, hv2⟩, hr.tr hv1 hu1⟩
  filter_upwards [ae_of_dn hD, ae_fl] with G h1 h2
  rintro ⟨p, hp, hpG⟩
  obtain ⟨q, hq, (⟨a, ha, hqa⟩ | h)⟩ := h1
  · exact ⟨f a, ⟨a, ha, rfl⟩, h2.up _ hq _ (hr.tr hqa (hf a ha).2)⟩
  · exact absurd (h2.cmp hq hpG) (h p hp)

/-- Statements about the generic filter that are decided by conditions. -/
def Dec (r : P → P → Prop) (φ : Set P → Prop) : Prop :=
  ∃ S : Set P, ∀ᶠ G in ae r, φ G ↔ ∃ q ∈ S, q ∈ G

omit hr in
theorem Dec.op (S : Set P) : Dec r (fun G => ∃ q ∈ S, q ∈ G) := ⟨S, Eventually.of_forall fun _ => Iff.rfl⟩
omit hr in
theorem Dec.mem (p : P) : Dec r (fun G => p ∈ G) := ⟨{p}, Eventually.of_forall fun _ => by simp⟩
omit hr in
theorem Dec.congr {φ ψ : Set P → Prop} (h : Dec r φ) (h' : ∀ᶠ G in ae r, φ G ↔ ψ G) : Dec r ψ := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, by filter_upwards [hS, h'] with G h1 h2 using h2.symm.trans h1⟩

theorem ae_frc {φ : Set P → Prop} : ∀ᶠ G in ae r, (∃ q ∈ {q | frc r q φ}, q ∈ G) → φ G := by
  obtain ⟨S0, h1, h2, h3⟩ := pre hr {q | frc r q φ}
  have : ∀ᶠ G in ae r, ∀ q ∈ S0, q ∈ G → φ G := (eventually_countable_ball h2).2 fun q hq => h1 hq
  filter_upwards [h3, this] with G h4 h5 h6
  obtain ⟨a, ha, h⟩ := h4 h6
  exact h5 a ha h

theorem Dec.not {φ : Set P → Prop} (h : Dec r φ) : Dec r (fun G => ¬ φ G) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨{q | frc r q fun G => ¬ φ G}, ?_⟩
  have hD : Dn r {q | (∃ s ∈ S, r q s) ∨ frc r q fun G => ¬ φ G} := by
    intro p hp
    by_cases h : ∃ s ∈ S, Cmp r p s
    · obtain ⟨s, hs, u, h1, h2⟩ := h
      exact ⟨u, Or.inl ⟨s, hs, h2⟩, h1⟩
    · refine ⟨p, Or.inr ?_, hp⟩
      filter_upwards [hS, ae_fl] with G h1 h2 h3 h4
      obtain ⟨s, hs, h5⟩ := h1.1 h4
      exact h ⟨s, hs, h2.cmp h3 h5⟩
  filter_upwards [hS, ae_of_dn hD, ae_fl, ae_frc hr (φ := fun G => ¬ φ G)] with G h1 h2 h3 h4
  refine ⟨fun h => ?_, h4⟩
  obtain ⟨p, hp, (⟨s, hs, h5⟩ | h5)⟩ := h2
  · exact absurd (h1.2 ⟨s, hs, h3.up _ hp _ h5⟩) h
  · exact ⟨p, h5, hp⟩

omit hr in
theorem Dec.ex {ι : Type*} [Countable ι] {φ : ι → Set P → Prop} (h : ∀ i, Dec r (φ i)) :
    Dec r (fun G => ∃ i, φ i G) := by
  choose S hS using h
  refine ⟨⋃ i, S i, ?_⟩
  filter_upwards [eventually_countable_forall.2 hS] with G h
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨q, h1, h2⟩ := (h i).1 hi
    exact ⟨q, mem_iUnion.2 ⟨i, h1⟩, h2⟩
  · rintro ⟨q, h1, h2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact ⟨i, (h i).2 ⟨q, hi, h2⟩⟩

theorem Dec.all {ι : Type*} [Countable ι] {φ : ι → Set P → Prop} (h : ∀ i, Dec r (φ i)) :
    Dec r (fun G => ∀ i, φ i G) :=
  ((Dec.ex fun i => (h i).not hr).not hr).congr (Eventually.of_forall fun G => by simp)

omit hr in
theorem Dec.or {φ ψ : Set P → Prop} (h : Dec r φ) (h' : Dec r ψ) : Dec r (fun G => φ G ∨ ψ G) :=
  (Dec.ex (ι := Bool) (φ := fun b => if b then φ else ψ) (by rintro (_ | _) <;> simpa)).congr
    (Eventually.of_forall fun G => by simp [or_comm])
theorem Dec.imp {φ ψ : Set P → Prop} (h : Dec r φ) (h' : Dec r ψ) : Dec r (fun G => φ G → ψ G) :=
  ((h.not hr).or h').congr (Eventually.of_forall fun G => by simp [imp_iff_not_or])
theorem Dec.and {φ ψ : Set P → Prop} (h : Dec r φ) (h' : Dec r ψ) : Dec r (fun G => φ G ∧ ψ G) :=
  ((h.imp hr (h'.not hr)).not hr).congr (Eventually.of_forall fun G => by simp)
theorem Dec.iff {φ ψ : Set P → Prop} (h : Dec r φ) (h' : Dec r ψ) : Dec r (fun G => φ G ↔ ψ G) :=
  ((h.imp hr h').and hr (h'.imp hr h)).congr (Eventually.of_forall fun G => by simp [iff_def])
omit hr in
theorem Dec.cst (a : Prop) : Dec r (fun _ => a) := by
  refine ⟨{p | a}, ?_⟩
  by_cases h : a
  · have : Dn r (univ : Set P) := fun p hp => ⟨p, trivial, hp⟩
    filter_upwards [ae_of_dn this] with G hG
    simp only [h, true_iff]; obtain ⟨p, hp, -⟩ := hG; exact ⟨p, trivial, hp⟩
  · exact Eventually.of_forall fun G => by simp [h]

theorem not_frc {φ : Set P → Prop} (h : Dec r φ) {p : P} (hp : r p p) (hn : ¬ frc r p φ) :
    ∃ q, r q p ∧ frc r q fun G => ¬ φ G := by
  obtain ⟨S, hS⟩ := h.not hr
  by_contra hcon
  refine hn ?_
  filter_upwards [hS, ae_fl] with G h1 h2 h3
  by_contra h4
  obtain ⟨q, hq, h5⟩ := h1.1 h4
  obtain ⟨u, hu1, hu2⟩ := h2.cmp h3 h5
  refine hcon ⟨u, hu1, ?_⟩
  filter_upwards [hS, ae_fl] with G h1 h2 h3
  exact h1.2 ⟨q, hq, h2.up _ h3 _ hu2⟩

/-- a statement true at a generic filter is forced by one of its members -/
theorem Dec.frc_ae {φ : Set P → Prop} (h : Dec r φ) :
    ∀ᶠ G in ae r, φ G → ∃ q ∈ G, frc r q φ := by
  obtain ⟨S, hS⟩ := h
  filter_upwards [hS] with G h1 h2
  obtain ⟨q, hq, h3⟩ := h1.1 h2
  exact ⟨q, h3, by filter_upwards [hS] with G h4 h5 using h4.2 ⟨q, hq, h5⟩⟩

theorem ex_of_frc {p : P} (hp : r p p) {ι : Type*} [Countable ι] {φ : ι → Set P → Prop}
    (h : ∀ i, Dec r (φ i)) (hf : frc r p fun G => ∃ i, φ i G) : ∃ q i, r q p ∧ frc r q (φ i) := by
  obtain ⟨G, h1, h2, h3, h4⟩ := rs hr.toPO (hf.and (eventually_countable_forall.2
    fun i => (h i).frc_ae hr)) hp
  obtain ⟨i, hi⟩ := h3 h2
  obtain ⟨q, hq, h5⟩ := h4 i hi
  obtain ⟨u, hu, h6, h7⟩ := h1.dir p h2 q hq
  exact ⟨u, i, h6, h5.mono h7⟩

theorem cmp_of_frc {p : P} (hp : r p p) {S : Set P} (hf : frc r p fun G => ∃ q ∈ S, q ∈ G) :
    ∃ q ∈ S, Cmp r p q := by
  obtain ⟨G, h1, h2, h3⟩ := rs hr.toPO hf hp
  obtain ⟨q, hq, h4⟩ := h3 h2
  exact ⟨q, hq, h1.cmp h2 h4⟩

theorem name {ι : Type*} [Countable ι] {φ : ι → Set P → Prop} (h : ∀ n, Dec r (φ n)) (b : P) (hb : ¬ r b b) :
    ∃ s : ι → ℕ → P, ∀ᶠ G in ae r, ∀ n, φ n G ↔ ∃ k, s n k ∈ G := by
  have : ∀ n, ∃ s : ℕ → P, ∀ᶠ G in ae r, φ n G ↔ ∃ k, s k ∈ G := by
    intro n
    obtain ⟨S, hS⟩ := h n
    obtain ⟨S0, h1, h2, h3⟩ := pre hr S
    obtain ⟨f, hf⟩ := (h2.insert b).exists_eq_range (insert_nonempty _ _)
    refine ⟨f, ?_⟩
    filter_upwards [hS, h3, ae_fl] with G h4 h5 h6
    rw [h4]
    constructor
    · intro h
      obtain ⟨a, ha, h7⟩ := h5 h
      obtain ⟨k, hk⟩ : a ∈ range f := hf ▸ mem_insert_of_mem _ ha
      exact ⟨k, hk ▸ h7⟩
    · rintro ⟨k, hk⟩
      have : f k ∈ insert b S0 := hf ▸ mem_range_self k
      rcases this with h | h
      · exact absurd (h6.val _ (h ▸ hk)) hb
      · exact ⟨_, h1 h, hk⟩
  choose s hs using this
  exact ⟨s, eventually_countable_forall.2 hs⟩

end Gen
end QB
namespace QB
open Filter Set

def cl {P : Type} (r : P → P → Prop) (S : Set P) : Set P := {p | frc r p fun G => ∃ q ∈ S, q ∈ G}
def RB {P : Type} (r : P → P → Prop) : Type := {S : Set P // cl r S = S}

namespace RB
variable {P : Type} {r : P → P → Prop} [hr : Fact (Po r)]

theorem sub_cl (S : Set P) : S ⊆ cl r S := fun p hp =>
  show ∀ᶠ G in ae r, p ∈ G → ∃ q ∈ S, q ∈ G from Eventually.of_forall fun _ h => ⟨p, hp, h⟩
omit hr in
theorem cl_mono {S T : Set P} (h : S ⊆ T) : cl r S ⊆ cl r T := by
  intro p hp
  have hp' : ∀ᶠ G in ae r, p ∈ G → ∃ q ∈ S, q ∈ G := hp
  show ∀ᶠ G in ae r, p ∈ G → ∃ q ∈ T, q ∈ G
  filter_upwards [hp'] with G h1 h2
  obtain ⟨q, hq, h3⟩ := h1 h2
  exact ⟨q, h hq, h3⟩
theorem cl_cl (S : Set P) : cl r (cl r S) = cl r S := by
  refine Subset.antisymm (fun p hp => ?_) (sub_cl _)
  show ∀ᶠ G in ae r, p ∈ G → ∃ q ∈ S, q ∈ G
  have h1 : frc r p fun G => ∃ q ∈ cl r S, q ∈ G := hp
  filter_upwards [h1, ae_frc hr.out (φ := fun G => ∃ q ∈ S, q ∈ G)] with G h2 h3 h4
  exact h3 (h2 h4)

def mk (S : Set P) : RB r := ⟨cl r S, cl_cl S⟩
instance : PartialOrder (RB r) := PartialOrder.lift (fun b => b.1) Subtype.val_injective
theorem mk_le {S : Set P} {b : RB r} : mk S ≤ b ↔ S ⊆ b.1 := by
  constructor
  · intro h; exact (sub_cl S).trans h
  · intro h; have := cl_mono (r := r) h; rw [b.2] at this; exact this

def gi : GaloisInsertion (mk (r := r)) (fun b => b.1) where
  choice S _ := mk S
  gc _ _ := mk_le
  le_l_u b := sub_cl b.1
  choice_eq _ _ := rfl

noncomputable instance instCL : CompleteLattice (RB r) := gi.liftCompleteLattice

/-- the truth value `b` holds at the generic filter `G` -/
def ev (b : RB r) (G : Set P) : Prop := ∃ q ∈ b.1, q ∈ G

omit hr in
theorem dec_ev (b : RB r) : Dec r (ev b) := Dec.op _
omit hr in
theorem mem_iff {b : RB r} {q : P} : q ∈ b.1 ↔ frc r q (ev b) := by
  conv_lhs => rw [← b.2]
  rfl
theorem le_iff {b c : RB r} : b ≤ c ↔ ∀ᶠ G in ae r, ev b G → ev c G := by
  constructor
  · intro h
    exact Eventually.of_forall fun G ⟨q, hq, h1⟩ => ⟨q, h hq, h1⟩
  · intro h q hq
    refine mem_iff.2 ?_
    filter_upwards [h] with G h1 h2 using h1 ⟨q, hq, h2⟩
theorem ev_mk (S : Set P) : ∀ᶠ G in ae r, ev (r := r) (mk S) G ↔ ∃ q ∈ S, q ∈ G := by
  filter_upwards [ae_frc hr.out (φ := fun G => ∃ q ∈ S, q ∈ G)] with G h
  exact ⟨h, fun ⟨q, hq, h1⟩ => ⟨q, sub_cl S hq, h1⟩⟩
theorem ev_iSup {ι : Type*} (b : ι → RB r) : ∀ᶠ G in ae r, ev (⨆ i, b i) G ↔ ∃ i, ev (b i) G := by
  have : (⨆ i, b i) = mk (⋃ i, (b i).1) := by
    refine le_antisymm (iSup_le fun i => ?_) (mk_le.2 (iUnion_subset fun i => ?_))
    · exact (subset_iUnion (fun i => (b i).1) i).trans (sub_cl _)
    · exact le_iSup b i
  rw [this]
  filter_upwards [ev_mk (r := r) (⋃ i, (b i).1)] with G h
  rw [h]; simp only [mem_iUnion, ev]
  constructor
  · rintro ⟨q, ⟨i, hi⟩, h⟩; exact ⟨i, q, hi, h⟩
  · rintro ⟨i, q, hi, h⟩; exact ⟨q, ⟨i, hi⟩, h⟩
theorem ev_iInf {ι : Type*} [Countable ι] (b : ι → RB r) :
    ∀ᶠ G in ae r, ev (⨅ i, b i) G ↔ ∀ i, ev (b i) G := by
  filter_upwards [(Dec.all hr.out fun i => dec_ev (b i)).frc_ae hr.out,
    eventually_countable_forall.2 fun i => le_iff.1 (iInf_le b i)] with G h1 h2
  refine ⟨fun h i => h2 i h, fun h => ?_⟩
  obtain ⟨q, hq, h3⟩ := h1 h
  refine ⟨q, ?_, hq⟩
  have : (mk {q} : RB r) ≤ ⨅ i, b i := le_iInf fun i => mk_le.2 (by
    rintro _ rfl
    exact mem_iff.2 (h3.mono' fun G h => h i))
  exact this (sub_cl _ rfl)
theorem ev_sup (a b : RB r) : ∀ᶠ G in ae r, ev (a ⊔ b) G ↔ ev a G ∨ ev b G := by
  rw [sup_eq_iSup]
  filter_upwards [ev_iSup fun i : Bool => cond i a b] with G h
  rw [h]; simp [or_comm]
theorem ev_inf (a b : RB r) : ∀ᶠ G in ae r, ev (a ⊓ b) G ↔ ev a G ∧ ev b G := by
  rw [inf_eq_iInf]
  filter_upwards [ev_iInf fun i : Bool => cond i a b] with G h
  rw [h]; simp [and_comm]
theorem ev_bot : ∀ᶠ G in ae r, ¬ ev (⊥ : RB r) G := by
  rw [← iSup_of_empty (fun _ : Empty => (⊥ : RB r))]
  filter_upwards [ev_iSup fun _ : Empty => (⊥ : RB r)] with G h
  rw [h]; simp
theorem ev_top : ∀ᶠ G in ae r, ev (⊤ : RB r) G := by
  rw [← iInf_of_empty (fun _ : Empty => (⊥ : RB r))]
  filter_upwards [ev_iInf fun _ : Empty => (⊥ : RB r)] with G h
  rw [h]; simp

/-- the truth value of a statement -/
def val (r : P → P → Prop) [Fact (Po r)] (φ : Set P → Prop) : RB r := mk {q | frc r q φ}
theorem ev_val {φ : Set P → Prop} (h : Dec r φ) : ∀ᶠ G in ae r, ev (val r φ) G ↔ φ G := by
  filter_upwards [ev_mk (r := r) {q | frc r q φ}, ae_frc hr.out (φ := φ), h.frc_ae hr.out]
    with G h1 h2 h3
  rw [val, h1]
  exact ⟨h2, fun h => let ⟨q, h4, h5⟩ := h3 h; ⟨q, h5, h4⟩⟩

theorem ax1 (a b c : RB r) : (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ b ⊓ c := le_iff.2 (by
  filter_upwards [ev_sup a b, ev_sup a c, ev_inf (a ⊔ b) (a ⊔ c), ev_inf b c,
    ev_sup a (b ⊓ c)] with G h1 h2 h3 h4 h5
  rw [h3, h1, h2, h5, h4]; exact or_and_left.2)
theorem ax2 (b : RB r) : b ⊓ val r (fun G => ¬ ev b G) ≤ ⊥ := le_iff.2 (by
  filter_upwards [ev_inf b (val r fun G => ¬ ev b G), ev_val ((dec_ev b).not hr.out)]
    with G h1 h2 h3
  have h3' := h1.1 h3
  rw [h2] at h3'; exact absurd h3'.1 h3'.2)
theorem ax3 (b : RB r) : ⊤ ≤ b ⊔ val r (fun G => ¬ ev b G) := le_iff.2 (by
  filter_upwards [ev_sup b (val r fun G => ¬ ev b G), ev_val ((dec_ev b).not hr.out)]
    with G h1 h2 h3
  exact h1.2 (by rw [h2]; exact Classical.em _))

noncomputable instance instBA : BooleanAlgebra (RB r) :=
  { instCL.toLattice, instCL.toBoundedOrder with
    le_sup_inf := ax1
    compl := fun b => val r fun G => ¬ ev b G
    inf_compl_le_bot := ax2
    top_le_sup_compl := ax3 }
noncomputable instance instCBA : CompleteBooleanAlgebra (RB r) := { instCL, instBA with }

theorem ev_compl (b : RB r) : ∀ᶠ G in ae r, ev (bᶜ) G ↔ ¬ ev b G := ev_val ((dec_ev b).not hr.out)
theorem ev_himp (a b : RB r) : ∀ᶠ G in ae r, ev (a ⇨ b) G ↔ (ev a G → ev b G) := by
  rw [himp_eq]
  filter_upwards [ev_sup b aᶜ, ev_compl a] with G h1 h2
  rw [h1, h2]; exact or_comm.trans imp_iff_not_or.symm
theorem eq_top {b : RB r} (h : ∀ᶠ G in ae r, ev b G) : b = ⊤ :=
  top_le_iff.1 (le_iff.2 (h.mono fun _ h _ => h))
theorem eq_bot {b : RB r} (h : ∀ᶠ G in ae r, ¬ ev b G) : b = ⊥ :=
  le_bot_iff.1 (le_iff.2 (h.mono fun _ h h' => absurd h' h))
theorem eq_bot' {b : RB r} (h : ∀ p, r p p → ¬ frc r p (ev b)) : b = ⊥ := by
  refine eq_bot ?_
  by_contra hcon
  refine hcon ?_
  have hD : Dn r {q | frc r q fun G => ¬ ev b G} := fun p hp => by
    obtain ⟨q, hq, h2⟩ := not_frc hr.out (dec_ev b) hp (h p hp)
    exact ⟨q, h2, hq⟩
  filter_upwards [ae_of_dn hD, ae_frc hr.out (φ := fun G => ¬ ev b G)] with G ⟨p, h1, h2⟩ h3
  exact h3 ⟨p, h2, h1⟩

end RB
end QB
namespace QB
open Filter Set

theorem pig {I C W : Type} [Countable W] (f : I → C → W) : ∀ (n : ℕ) (A : Set I) (s : I → Finset C),
    ¬ A.Countable → (∀ i ∈ A, (s i).card ≤ n) →
    ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ ∀ c ∈ s i, c ∈ s j → f i c = f j c := by
  classical
  intro n
  induction n with
  | zero =>
    intro A s hA hs
    have : A.Nontrivial := by
      by_contra h
      exact hA (Set.not_nontrivial_iff.1 h).countable
    obtain ⟨i, hi, j, hj, hij⟩ := this
    refine ⟨i, hi, j, hj, hij, fun c hc => ?_⟩
    have := Finset.card_eq_zero.1 (Nat.le_zero.1 (hs i hi))
    simp [this] at hc
  | succ n ih =>
    intro A s hA hs
    by_cases h : ∃ c, ¬ {i ∈ A | c ∈ s i}.Countable
    · obtain ⟨c, hc⟩ := h
      have : ∃ w, ¬ {i ∈ A | c ∈ s i ∧ f i c = w}.Countable := by
        by_contra hcon
        push Not at hcon
        refine hc ((countable_iUnion hcon).mono fun i hi => ?_)
        exact mem_iUnion.2 ⟨f i c, hi.1, hi.2, rfl⟩
      obtain ⟨w, hw⟩ := this
      obtain ⟨i, hi, j, hj, hij, h⟩ := ih _ (fun i => (s i).erase c) hw (by
        rintro i ⟨hi, hi', -⟩
        have := hs i hi
        rw [Finset.card_erase_of_mem hi']; omega)
      refine ⟨i, hi.1, j, hj.1, hij, fun d hd hd' => ?_⟩
      by_cases hdc : d = c
      · rw [hdc, hi.2.2, hj.2.2]
      · exact h d (Finset.mem_erase.2 ⟨hdc, hd⟩) (Finset.mem_erase.2 ⟨hdc, hd'⟩)
    · push Not at h
      obtain ⟨i, hi⟩ : A.Nonempty := by
        by_contra h; exact hA (by rw [not_nonempty_iff_eq_empty.1 h]; exact countable_empty)
      have hB : ({i} ∪ ⋃ c ∈ s i, {j ∈ A | c ∈ s j}).Countable :=
        (countable_singleton i).union ((s i).countable_toSet.biUnion fun c _ => h c)
      obtain ⟨j, hj, hj'⟩ : ∃ j ∈ A, j ∉ ({i} ∪ ⋃ c ∈ s i, {j ∈ A | c ∈ s j}) := by
        by_contra hcon
        push Not at hcon
        exact hA (hB.mono hcon)
      refine ⟨i, hi, j, hj, fun h => hj' (Or.inl h.symm), fun c hc hc' => ?_⟩
      exact (hj' (Or.inr (mem_iUnion₂.2 ⟨c, hc, hj, hc'⟩))).elim

structure Sys (C Cd Z X : Type) where
  ok : Cd → Prop
  su : Cd → Finset C
  E : Cd → C → Finset Z
  J : Cd → C → Z → ℕ → Cd
  bad : Cd
  bad_ok : ¬ ok bad
  badt : ∀ c, E bad c = ∅ ∧ J bad c = fun _ _ => bad
  triv : ∀ p c, c ∉ su p → E p c = ∅ ∧ J p c = fun _ _ => bad
  mkc : ∀ (s : Finset C) (E' : C → Finset Z) (J' : C → Z → ℕ → Cd),
    (∀ c, c ∉ s → E' c = ∅ ∧ J' c = fun _ _ => bad) → ∃ p, ok p ∧ E p = E' ∧ J p = J'
  Sp : C → X → Set Cd → Set (Set Z)
  Sp0 : ∀ c e G, ∅ ∈ Sp c e G
  SpU : ∀ c e G A B, A ∈ Sp c e G → B ∈ Sp c e G → A ∪ B ∈ Sp c e G

def nm {Cd Z : Type} (J : Z → ℕ → Cd) (G : Set Cd) : Set Z := {z | ∃ k, J z k ∈ G}

namespace Sys
variable {C Cd Z X : Type} [LinearOrder C] [WellFoundedLT C] (S : Sys C Cd Z X)

/-- the order of the iteration below `c` -/
noncomputable def Le : C → Cd → Cd → Prop := WellFounded.fix (wellFounded_lt (α := C)) fun c ih q p =>
  (S.ok q ∧ ∀ d (h : d < c), ∀ e, frc (ih d h) q fun G => nm (S.J q d) G ∈ S.Sp d e G) ∧
  (S.ok p ∧ ∀ d (h : d < c), ∀ e, frc (ih d h) p fun G => nm (S.J p d) G ∈ S.Sp d e G) ∧
  ∀ d (h : d < c), S.E p d ⊆ S.E q d ∧ frc (ih d h) q fun G =>
    nm (S.J p d) G ⊆ nm (S.J q d) G ∧ ∀ z ∈ S.E q d, z ∉ S.E p d → z ∉ nm (S.J p d) G

def Vl (c : C) (p : Cd) : Prop :=
  S.ok p ∧ ∀ d < c, ∀ e, frc (S.Le d) p fun G => nm (S.J p d) G ∈ S.Sp d e G
def At (d : C) (q p : Cd) : Prop :=
  S.E p d ⊆ S.E q d ∧ frc (S.Le d) q fun G =>
    nm (S.J p d) G ⊆ nm (S.J q d) G ∧ ∀ z ∈ S.E q d, z ∉ S.E p d → z ∉ nm (S.J p d) G

variable {S}
theorem le_def {c : C} {q p : Cd} :
    S.Le c q p ↔ S.Vl c q ∧ S.Vl c p ∧ ∀ d < c, S.At d q p := by
  unfold Le; rw [WellFounded.fix_eq]; rfl

theorem at_rfl {d : C} {p : Cd} : S.At d p p :=
  ⟨Finset.Subset.refl _, Eventually.of_forall fun _ _ => ⟨Subset.rfl, fun _ h h' => absurd h h'⟩⟩
theorem le_self {c : C} {p : Cd} : S.Le c p p ↔ S.Vl c p := by
  rw [le_def]; exact ⟨fun h => h.1, fun h => ⟨h, h, fun _ _ => at_rfl⟩⟩
theorem Vl.mono {c d : C} (hd : d ≤ c) {p : Cd} (h : S.Vl c p) : S.Vl d p :=
  ⟨h.1, fun e he => h.2 e (he.trans_le hd)⟩
theorem Le.mono {c d : C} (hd : d ≤ c) {q p : Cd} (h : S.Le c q p) : S.Le d q p := by
  rw [le_def] at h ⊢
  exact ⟨h.1.mono hd, h.2.1.mono hd, fun e he => h.2.2 e (he.trans_le hd)⟩

theorem po (c : C) : PO (S.Le c) where
  l h := le_self.2 (le_def.1 h).1
  r' h := le_self.2 (le_def.1 h).2.1
  tr := by
    intro q p o h1 h2
    have h1' := h1; have h2' := h2
    rw [le_def] at h1 h2 ⊢
    refine ⟨h1.1, h2.2.1, fun d hd => ?_⟩
    obtain ⟨a1, a2⟩ := h1.2.2 d hd
    obtain ⟨b1, b2⟩ := h2.2.2 d hd
    refine ⟨b1.trans a1, ?_⟩
    filter_upwards [a2, b2.mono (h1'.mono hd.le)] with G h3 h4 h5
    obtain ⟨h3, h3'⟩ := h3 h5
    obtain ⟨h4, h4'⟩ := h4 h5
    refine ⟨h4.trans h3, fun z hz hz' hz'' => ?_⟩
    by_cases hp : z ∈ S.E p d
    · exact h4' z hp hz' hz''
    · exact h3' z hz hp (h4 hz'')

/-- conditions that agree below `c` are equivalent -/
theorem agr (c : C) : ∀ {q q' : Cd}, S.ok q' → (∀ d < c, S.E q' d = S.E q d ∧ S.J q' d = S.J q d) →
    S.Vl c q → S.Le c q' q ∧ S.Le c q q' := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro q q' h1 h2 h3
    have hv : S.Vl c q' := by
      refine ⟨h1, fun d hd e => ?_⟩
      rw [(h2 d hd).2]
      exact (h3.2 d hd e).mono (ih d hd h1 (fun e he => h2 e (he.trans hd)) (h3.mono hd.le)).1
    have ha : ∀ d < c, S.At d q' q ∧ S.At d q q' := by
      intro d hd
      unfold At
      rw [(h2 d hd).1, (h2 d hd).2]
      exact ⟨at_rfl (S := S) (p := q) |>.imp_right fun _ => Eventually.of_forall fun _ _ =>
        ⟨Subset.rfl, fun _ h h' => absurd h h'⟩, at_rfl⟩
    exact ⟨le_def.2 ⟨hv, h3, fun d hd => (ha d hd).1⟩, le_def.2 ⟨h3, hv, fun d hd => (ha d hd).2⟩⟩

/-- change a condition at one coordinate, after extending it below that coordinate -/
theorem ext1 {c d : C} (hd : d < c) {p r : Cd} (hp : S.Vl c p) (hr : S.Le d r p)
    (E' : Finset Z) (J' : Z → ℕ → Cd) (hE : S.E p d ⊆ E')
    (h1 : frc (S.Le d) r fun G => nm (S.J p d) G ⊆ nm J' G ∧
      ∀ z ∈ E', z ∉ S.E p d → z ∉ nm (S.J p d) G)
    (h2 : ∀ e, frc (S.Le d) r fun G => nm J' G ∈ S.Sp d e G) :
    ∃ q, S.Le c q p ∧ S.Le d q r ∧ S.E q d = E' ∧ S.J q d = J' := by
  classical
  have hrv := (le_def.1 hr).1
  obtain ⟨q, ho, hqE, hqJ⟩ := S.mkc (S.su r ∪ S.su p ∪ {d})
    (fun e => if e < d then S.E r e else if e = d then E' else S.E p e)
    (fun e => if e < d then S.J r e else if e = d then J' else S.J p e) (by
      intro e he
      simp only [Finset.mem_union, Finset.mem_singleton, not_or] at he
      by_cases h : e < d
      · simpa [h] using S.triv r e he.1.1
      · simpa [h, he.2] using S.triv p e he.1.2)
  have h3 : ∀ e < d, S.E q e = S.E r e ∧ S.J q e = S.J r e := fun e he => by simp [hqE, hqJ, he]
  have h4 : S.E q d = E' ∧ S.J q d = J' := by simp [hqE, hqJ]
  have h5 : ∀ e, d < e → S.E q e = S.E p e ∧ S.J q e = S.J p e := fun e he => by
    simp [hqE, hqJ, he.ne', not_lt.2 he.le]
  have h6 := agr d ho h3 hrv
  have key : ∀ e ≤ c, S.Le e q p := by
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro hec
      rcases le_or_gt e d with hed | hed
      · exact ((po d).tr h6.1 hr).mono hed
      have hlow := (le_def.1 ((po d).tr h6.1 hr))
      refine le_def.2 ⟨⟨ho, fun a ha x => ?_⟩, hp.mono hec, fun a ha => ?_⟩
      · rcases lt_trichotomy a d with h | rfl | h
        · exact hlow.1.2 a h x
        · rw [h4.2]; exact (h2 x).mono h6.1
        · rw [(h5 a h).2]; exact (hp.2 a (ha.trans_le hec) x).mono (ih a ha (ha.le.trans hec))
      · rcases lt_trichotomy a d with h | rfl | h
        · exact hlow.2.2 a h
        · unfold At; rw [h4.1, h4.2]; exact ⟨hE, h1.mono h6.1⟩
        · unfold At; rw [(h5 a h).1, (h5 a h).2]
          exact ⟨Finset.Subset.refl _, Eventually.of_forall fun _ _ => ⟨Subset.rfl, fun _ h h' => absurd h h'⟩⟩
  exact ⟨q, key c le_rfl, h6.1, h4⟩

theorem am {c d : C} (hd : d ≤ c) {p r : Cd} (hp : S.Vl c p) (hr : S.Le d r p) :
    ∃ q, S.Le c q p ∧ S.Le d q r := by
  rcases hd.eq_or_lt with rfl | hd
  · exact ⟨r, hr, (po _).l hr⟩
  · obtain ⟨q, h1, h2, -⟩ := ext1 hd hp hr (S.E p d) (S.J p d) (Finset.Subset.refl _)
      (Eventually.of_forall fun _ _ => ⟨Subset.rfl, fun _ h h' => absurd h h'⟩)
      fun e => (hp.2 d hd e).mono hr
    exact ⟨q, h1, h2⟩

theorem nm_bad {c : C} {G : Set Cd} (hG : Fl (S.Le c) G) : nm (fun (_ : Z) (_ : ℕ) => S.bad) G = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z ⟨_, h⟩ => ?_
  exact S.bad_ok (le_self.1 (hG.val _ h)).1

/-- union of two names -/
def un (J J' : Z → ℕ → Cd) : Z → ℕ → Cd := fun z k => if k % 2 = 0 then J z (k / 2) else J' z (k / 2)
omit [LinearOrder C] [WellFoundedLT C] in
theorem nm_un (J J' : Z → ℕ → Cd) (G : Set Cd) : nm (un J J') G = nm J G ∪ nm J' G := by
  ext z; constructor
  · rintro ⟨k, hk⟩
    unfold un at hk; split_ifs at hk
    · exact Or.inl ⟨_, hk⟩
    · exact Or.inr ⟨_, hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine ⟨2 * k, ?_⟩; simpa [un] using hk
    · refine ⟨2 * k + 1, ?_⟩
      have e1 : (2 * k + 1) % 2 = 1 := by omega
      have e2 : (2 * k + 1) / 2 = k := by omega
      simpa [un, e1, e2] using hk

theorem cmp_of {c : C} {p q : Cd} (hp : S.Vl c p) (hq : S.Vl c q)
    (h : ∀ d ∈ S.su p, d ∈ S.su q → S.E p d = S.E q d) :
    ∃ u, S.Le c u p ∧ S.Le c u q ∧ ∀ d z, z ∈ S.E u d ↔ z ∈ S.E p d ∨ z ∈ S.E q d := by
  classical
  obtain ⟨u, ho, huE, huJ⟩ := S.mkc (S.su p ∪ S.su q) (fun e => S.E p e ∪ S.E q e)
    (fun e => if e ∈ S.su p ∪ S.su q then un (S.J p e) (S.J q e) else fun _ _ => S.bad) (by
      intro e he
      have he' := he
      simp only [Finset.mem_union, not_or] at he
      simp only [(S.triv p e he.1).1, (S.triv q e he.2).1, he', if_false]; simp)
  have hJ : ∀ d {c' G}, Fl (S.Le c') G → nm (S.J u d) G = nm (S.J p d) G ∪ nm (S.J q d) G := by
    intro d c' G hG
    simp only [huJ]; split_ifs with h
    · exact nm_un _ _ _
    · simp only [Finset.mem_union, not_or] at h
      rw [(S.triv p d h.1).2, (S.triv q d h.2).2, nm_bad hG]; simp
  have key : ∀ e ≤ c, S.Le e u p ∧ S.Le e u q := by
    intro e
    induction e using WellFoundedLT.induction with
    | ind e ih =>
      intro hec
      have hv : S.Vl e u := by
        refine ⟨ho, fun a ha x => ?_⟩
        obtain ⟨i1, i2⟩ := ih a ha (ha.le.trans hec)
        filter_upwards [(hp.2 a (ha.trans_le hec) x).mono i1, (hq.2 a (ha.trans_le hec) x).mono i2,
          ae_fl] with G h1 h2 h3 h4
        rw [hJ a h3]; exact S.SpU _ _ _ _ _ (h1 h4) (h2 h4)
      refine ⟨le_def.2 ⟨hv, hp.mono hec, fun a ha => ?_⟩, le_def.2 ⟨hv, hq.mono hec, fun a ha => ?_⟩⟩
      · refine ⟨by simp [huE], ?_⟩
        filter_upwards [ae_fl] with G h3 h4
        refine ⟨by rw [hJ a h3]; exact subset_union_left, fun z hz hz' => ?_⟩
        by_cases hap : a ∈ S.su p
        · by_cases haq : a ∈ S.su q
          · simp only [huE, h a hap haq, Finset.union_self] at hz hz'; exact absurd hz hz'
          · simp only [huE, (S.triv q a haq).1, Finset.union_empty] at hz; exact absurd hz hz'
        · rw [(S.triv p a hap).2, nm_bad h3]; simp
      · refine ⟨by simp [huE], ?_⟩
        filter_upwards [ae_fl] with G h3 h4
        refine ⟨by rw [hJ a h3]; exact subset_union_right, fun z hz hz' => ?_⟩
        by_cases haq : a ∈ S.su q
        · by_cases hap : a ∈ S.su p
          · simp only [huE, h a hap haq, Finset.union_self] at hz hz'; exact absurd hz hz'
          · simp only [huE, (S.triv p a hap).1, Finset.empty_union] at hz; exact absurd hz hz'
        · rw [(S.triv q a haq).2, nm_bad h3]; simp
  exact ⟨u, (key c le_rfl).1, (key c le_rfl).2, fun d z => by rw [huE]; exact Finset.mem_union⟩

theorem unc_card {I : Type} {A : Set I} (hA : ¬ A.Countable) (g : I → ℕ) :
    ∃ n, ¬ {i ∈ A | g i = n}.Countable := by
  by_contra hcon
  push Not at hcon
  refine hA ((countable_iUnion hcon).mono fun i hi => ?_)
  exact mem_iUnion.2 ⟨g i, hi, rfl⟩

variable [Countable Z]
theorem ppo (c : C) : Po (S.Le c) where
  toPO := po c
  cc := by
    intro A h1 h2
    by_contra hA
    obtain ⟨n, hn⟩ := unc_card hA fun p => (S.su p).card
    obtain ⟨p, hp, q, hq, hpq, h⟩ := pig S.E n _ S.su hn fun i hi => hi.2.le
    obtain ⟨u, h3, h4, -⟩ := cmp_of (le_self.1 (h1 p hp.1)) (le_self.1 (h1 q hq.1)) h
    exact h2 p hp.1 q hq.1 hpq ⟨u, h3, h4⟩

variable (S)
/-- the generic filter below `d` -/
def up (d : C) (G : Set Cd) : Set Cd := {p | ∃ q ∈ G, S.Le d q p}
variable {S}

omit [Countable Z] in
theorem up_fl {c d : C} (hd : d ≤ c) {G : Set Cd} (hG : Fl (S.Le c) G) : Fl (S.Le d) (S.up d G) := by
  refine ⟨fun p ⟨q, _, h⟩ => (po d).r' h, fun p ⟨q, hq, h⟩ s hs => ⟨q, hq, (po d).tr h hs⟩, ?_⟩
  rintro p ⟨p', hp', h⟩ q ⟨q', hq', h'⟩
  obtain ⟨s, hs, h1, h2⟩ := hG.dir _ hp' _ hq'
  exact ⟨s, ⟨s, hs, ((po c).l h1).mono hd⟩, (po d).tr (h1.mono hd) h, (po d).tr (h2.mono hd) h'⟩
omit [Countable Z] in
theorem mem_up {c d : C} (hd : d ≤ c) {G : Set Cd} (hG : Fl (S.Le c) G) {p : Cd} (hp : p ∈ G) :
    p ∈ S.up d G := ⟨p, hp, (hG.val _ hp).mono hd⟩

omit [Countable Z] in
theorem tend {c d : C} (hd : d ≤ c) : Tendsto (S.up d) (ae (S.Le c)) (ae (S.Le d)) := by
  rintro T ⟨D, h1, h2⟩
  refine ⟨fun n => {q | ∃ p ∈ D n, S.Le d q p}, fun n p hp => ?_, fun G hG h => ?_⟩
  · obtain ⟨r, hr, h3⟩ := h1 n p (hp.mono hd)
    obtain ⟨q, h4, h5⟩ := am hd (le_self.1 hp) h3
    exact ⟨q, ⟨r, hr, h5⟩, h4⟩
  · refine h2 _ (up_fl hd hG) fun n => ?_
    obtain ⟨q, hq, p, hp, h3⟩ := h n
    exact ⟨p, ⟨q, hq, h3⟩, hp⟩

omit [Countable Z] in
theorem frc_up {c d : C} (hd : d ≤ c) {p : Cd} {φ : Set Cd → Prop}
    (h : frc (S.Le d) p φ) : frc (S.Le c) p fun G => φ (S.up d G) := by
  filter_upwards [(tend hd).eventually h, ae_fl] with G h1 h2 h3 using h1 (mem_up hd h2 h3)

theorem dec_up {c d : C} (hd : d ≤ c) {φ : Set Cd → Prop} (h : Dec (S.Le d) φ) :
    Dec (S.Le c) fun G => φ (S.up d G) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨{q | ∃ p ∈ T, S.Le d q p}, ?_⟩
  filter_upwards [(tend hd).eventually hT] with G h1
  rw [h1]
  exact ⟨fun ⟨p, hp, q, hq, h⟩ => ⟨q, ⟨p, hp, h⟩, hq⟩, fun ⟨q, ⟨p, hp, h⟩, hq⟩ => ⟨p, hp, q, hq, h⟩⟩

theorem frc_dn {c d : C} (hd : d ≤ c) {p : Cd} (hp : S.Vl c p) {φ : Set Cd → Prop}
    (hφ : Dec (S.Le d) φ) (h : frc (S.Le c) p fun G => φ (S.up d G)) : frc (S.Le d) p φ := by
  by_contra hcon
  obtain ⟨q, h1, h2⟩ := not_frc (ppo d) hφ (le_self.2 (hp.mono hd)) hcon
  obtain ⟨u, h3, h4⟩ := am hd hp h1
  obtain ⟨G, g1, g2, g3⟩ := rs (po c) (h.and (frc_up hd (h2.mono h4))) ((po c).l h3)
  exact g3.2 g2 (g3.1 (g1.up _ g2 _ h3))

/-- `p` only has coordinates below `d` -/
def Bd (d : C) (p : Cd) : Prop := ∀ e, d ≤ e → S.E p e = ∅ ∧ S.J p e = fun _ _ => S.bad

omit [Countable Z] in
theorem bd_le {c d : C} {q p : Cd} (hq : S.Vl c q) (hp : S.Bd d p) (h : S.Le d q p) :
    S.Le c q p := by
  have h' := le_def.1 h
  refine le_def.2 ⟨hq, ⟨h'.2.1.1, fun a ha x => ?_⟩, fun a ha => ?_⟩
  · rcases lt_or_ge a d with h1 | h1
    · exact h'.2.1.2 a h1 x
    · rw [(hp a h1).2]; filter_upwards [ae_fl] with G hG _
      rw [nm_bad hG]; exact S.Sp0 _ _ _
  · rcases lt_or_ge a d with h1 | h1
    · exact h'.2.2 a h1
    · unfold At; rw [(hp a h1).2, (hp a h1).1]
      refine ⟨by simp, ?_⟩
      filter_upwards [ae_fl] with G hG _
      rw [nm_bad hG]; simp

omit [Countable Z] in
theorem bd_mem {c d : C} (hd : d ≤ c) {p : Cd} (hp : S.Bd d p) {G : Set Cd} (hG : Fl (S.Le c) G) :
    p ∈ S.up d G ↔ p ∈ G :=
  ⟨fun ⟨q, hq, h⟩ => hG.up _ hq _ (bd_le (le_self.1 (hG.val _ hq)) hp h), mem_up hd hG⟩

omit [Countable Z] in
theorem up_up {c d e : C} (hd : d ≤ c) (he : e ≤ d) {G : Set Cd} (hG : Fl (S.Le c) G) :
    S.up e (S.up d G) = S.up e G := by
  ext p; constructor
  · rintro ⟨q, ⟨s, hs, h1⟩, h2⟩; exact ⟨s, hs, (po e).tr (h1.mono he) h2⟩
  · rintro ⟨q, hq, h⟩; exact ⟨q, mem_up hd hG hq, h⟩

variable (S) in
/-- the generic set added at `d` -/
def gs (d : C) (G : Set Cd) : Set Z := {z | ∃ p ∈ G, z ∈ S.E p d}

theorem gs_ae {c d : C} (hd : d < c) (p : Cd) : ∀ᶠ G in ae (S.Le c), p ∈ G →
    ∀ z ∈ S.gs d G, z ∉ S.E p d → z ∉ nm (S.J p d) (S.up d G) := by
  have h : ∀ z, ∀ᶠ G in ae (S.Le c), (∃ q ∈ {q | frc (S.Le c) q
      fun G => z ∉ nm (S.J p d) (S.up d G)}, q ∈ G) → z ∉ nm (S.J p d) (S.up d G) :=
    fun z => ae_frc (ppo c)
  filter_upwards [eventually_countable_forall.2 h, ae_fl] with G h1 h2 h3 z ⟨q, hq, hz⟩ hz'
  obtain ⟨s, hs, h4, h5⟩ := h2.dir _ h3 _ hq
  refine h1 z ⟨s, ?_, hs⟩
  have h6 := (le_def.1 h4).2.2 d hd
  have h7 := (le_def.1 h5).2.2 d hd
  filter_upwards [frc_up hd.le h6.2] with G h8 h9 using (h8 h9).2 z (h7.1 hz) hz'

theorem dec_gs {c d : C} (z : Z) : Dec (S.Le c) fun G => z ∈ S.gs d G :=
  (Dec.op {p | z ∈ S.E p d}).congr (Eventually.of_forall fun G => by simp [gs, and_comm])

theorem dec_nm {c : C} (J : Z → ℕ → Cd) (z : Z) : Dec (S.Le c) fun G => z ∈ nm J G :=
  Dec.ex fun k => Dec.mem (J z k)

end Sys
end QB
namespace QB
open Filter Set
namespace Sys
variable {C Cd Z X : Type} [LinearOrder C] [WellFoundedLT C] {S : Sys C Cd Z X} [Countable Z]

omit [Countable Z] in
theorem exists_one (S : Sys C Cd Z X) : ∃ o, ∀ c p, S.Vl c p → S.Le c p o := by
  obtain ⟨o, ho, hE, hJ⟩ := S.mkc ∅ (fun _ => ∅) (fun _ _ _ => S.bad) (fun _ _ => ⟨rfl, rfl⟩)
  refine ⟨o, fun c p hp => le_def.2 ⟨hp, ⟨ho, fun d hd e => ?_⟩, fun d hd => ⟨by simp [hE], ?_⟩⟩⟩
  · rw [hJ]; filter_upwards [ae_fl] with G hG _
    rw [nm_bad hG]; exact S.Sp0 _ _ _
  · rw [hJ]; filter_upwards [ae_fl] with G hG _
    rw [nm_bad hG]; simp

omit [Countable Z] in
theorem trunc {c c0 : C} (h0 : c0 < c) (hl : ∀ d < c, ∃ e < c, d < e) {p : Cd} (hp : S.Vl c p) :
    ∃ p' d, c0 ≤ d ∧ d < c ∧ S.Bd d p' ∧ S.Le c p' p ∧ S.Le c p p' := by
  classical
  obtain ⟨q, ho, hE, hJ⟩ := S.mkc ((S.su p).filter (· < c)) (fun e => if e < c then S.E p e else ∅)
    (fun e => if e < c then S.J p e else fun _ _ => S.bad) (by
      intro e he
      by_cases h : e < c
      · simp only [h, if_true]; exact S.triv p e fun h' => he (Finset.mem_filter.2 ⟨h', h⟩)
      · simp [h])
  have hb : ∀ T : Finset C, ∃ d, c0 ≤ d ∧ d < c ∧ ∀ e ∈ T, e < c → e < d := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨c0, le_rfl, h0, by simp⟩
    | insert a T _ ih =>
      obtain ⟨d, h1, h2, h3⟩ := ih
      by_cases ha : a < c
      · obtain ⟨e, he, h4⟩ := hl (max a d) (max_lt ha h2)
        refine ⟨e, h1.trans ((le_max_right a d).trans h4.le), he, fun x hx hxc => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact (le_max_left _ _).trans_lt h4
        · exact (h3 x hx hxc).trans_le ((le_max_right a d).trans h4.le)
      · refine ⟨d, h1, h2, fun x hx hxc => ?_⟩
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact absurd hxc ha
        · exact h3 x hx hxc
  obtain ⟨d, h1, h2, h3⟩ := hb (S.su p)
  have ha := agr (S := S) c (q := p) (q' := q) ho (fun e he => by simp [hE, hJ, he]) hp
  refine ⟨q, d, h1, h2, fun e he => ?_, ha.1, ha.2⟩
  rw [hE, hJ]
  by_cases hec : e < c
  · simp only [hec, if_true]
    exact S.triv p e fun h' => absurd (h3 e h' hec) (not_lt.2 he)
  · simp [hec]

structure Fam (S : Sys C Cd Z X) (c0 : C) {Θ : Type} (A : Θ → Set Cd → Set ℕ) : Prop where
  dec : ∀ c, c0 ≤ c → ∀ i n, Dec (S.Le c) fun G => n ∈ A i G
  up : ∀ c d, c0 ≤ d → d ≤ c → ∀ G, Fl (S.Le c) G → ∀ i, A i (S.up d G) = A i G

variable {Θ : Type}
def HH (S : Sys C Cd Z X) (A : Θ → Set Cd → Set ℕ) (c : C) : Prop :=
  ∀ P : Set Cd → Set ℕ, (∀ n, Dec (S.Le c) fun G => n ∈ P G) →
    {i | ∃ r, S.Vl c r ∧ frc (S.Le c) r (fun G => ∀ N, ∃ n, N ≤ n ∧ n ∈ P G) ∧
      ∃ m, frc (S.Le c) r fun G => ∀ n, n ∈ P G → m ≤ n → n ∈ A i G}.Countable

theorem dec_inf {c : C} {P : Set Cd → Set ℕ} (hP : ∀ n, Dec (S.Le c) fun G => n ∈ P G) :
    Dec (S.Le c) fun G => ∀ N, ∃ n, N ≤ n ∧ n ∈ P G :=
  Dec.all (ppo c) fun N => Dec.ex fun n => (Dec.cst _).and (ppo c) (hP n)

theorem unc_fib {I W : Type} [Countable W] {A : Set I} (hA : ¬ A.Countable) (g : I → W) :
    ∃ n, ¬ {i ∈ A | g i = n}.Countable := by
  by_contra hcon
  push Not at hcon
  refine hA ((countable_iUnion hcon).mono fun i hi => ?_)
  exact mem_iUnion.2 ⟨g i, hi, rfl⟩

theorem frc_all {P ι : Type} {r : P → P → Prop} [Countable ι] {p : P} {φ : ι → Set P → Prop}
    (h : ∀ i, frc r p (φ i)) : frc r p fun G => ∀ i, φ i G := by
  filter_upwards [eventually_countable_forall.2 h] with G h1 h2 i using h1 i h2

theorem hlim {c0 c : C} {A : Θ → Set Cd → Set ℕ} (hA : Fam S c0 A) (h0 : c0 < c)
    (hl : ∀ d < c, ∃ e < c, d < e) (ih : ∀ d, c0 ≤ d → d < c → HH S A d) : HH S A c := by
  classical
  intro P hP
  obtain ⟨s, hs⟩ := name (ppo (S := S) c) hP S.bad fun h => S.bad_ok (le_self.1 h).1
  have ht : ∀ n k, ∃ p' d, c0 ≤ d ∧ d < c ∧ S.Bd d p' ∧
      ∀ G, Fl (S.Le c) G → (s n k ∈ G ↔ p' ∈ G) := by
    intro n k
    by_cases hv : S.Vl c (s n k)
    · obtain ⟨p', d, h1, h2, h3, h4, h5⟩ := trunc h0 hl hv
      exact ⟨p', d, h1, h2, h3, fun G hG => ⟨fun h => hG.up _ h _ h5, fun h => hG.up _ h _ h4⟩⟩
    · obtain ⟨o, ho⟩ := exists_one S
      have hb : ∀ G, Fl (S.Le c) G → s n k ∉ G := fun G hG h => hv (le_self.1 (hG.val _ h))
      obtain ⟨p', hp1, hp2, hp3⟩ := S.mkc ∅ (fun _ => ∅) (fun _ _ _ => S.bad) (fun _ _ => ⟨rfl, rfl⟩)
      by_cases hbb : ∀ e, c0 ≤ e → S.E S.bad e = ∅ ∧ S.J S.bad e = fun _ _ => S.bad
      · exact ⟨S.bad, c0, le_rfl, h0, hbb, fun G hG => ⟨fun h => absurd h (hb G hG),
          fun h => absurd (le_self.1 (hG.val _ h)).1 S.bad_ok⟩⟩
      · exact absurd (fun e _ => S.badt e) hbb
  choose t dd ht1 ht2 ht3 ht4 using ht
  by_contra hI
  set I := {i | ∃ r, S.Vl c r ∧ frc (S.Le c) r (fun G => ∀ N, ∃ n, N ≤ n ∧ n ∈ P G) ∧
      ∃ m, frc (S.Le c) r fun G => ∀ n, n ∈ P G → m ≤ n → n ∈ A i G}
  by_cases hB : ∃ d < c, ∀ n k, dd n k ≤ d
  · obtain ⟨d, hd, hdd⟩ := hB
    have h0d : c0 ≤ d := (ht1 0 0).trans (hdd 0 0)
    have hP' : ∀ᶠ G in ae (S.Le c), ∀ n, n ∈ P G ↔ n ∈ nm t (S.up d G) := by
      filter_upwards [hs, ae_fl] with G h1 h2 n
      rw [h1 n]
      refine exists_congr fun k => ?_
      rw [ht4 n k G h2, bd_mem hd.le (fun e he => ht3 n k e ((hdd n k).trans he)) h2]
    have hdec : ∀ n, Dec (S.Le d) fun G => n ∈ nm t G := fun n => Dec.ex fun k => Dec.mem _
    refine hI ((ih d h0d hd (nm t) hdec).mono ?_)
    rintro i ⟨r, h1, h2, m, h3⟩
    refine ⟨r, h1.mono hd.le, frc_dn hd.le h1 (dec_inf hdec) ?_, m, frc_dn hd.le h1
      (Dec.all (ppo d) fun n => (hdec n).imp (ppo d) ((Dec.cst _).imp (ppo d) (hA.dec d h0d i n))) ?_⟩
    · filter_upwards [h2, hP'] with G h4 h5 h6 N
      obtain ⟨n, hn, h7⟩ := h4 h6 N
      exact ⟨n, hn, (h5 n).1 h7⟩
    · filter_upwards [h3, hP', ae_fl] with G h4 h5 h6 h7 n hn hm
      rw [hA.up c d h0d hd.le G h6]
      exact h4 h7 n ((h5 n).2 hn) hm
  · push Not at hB
    haveI : Nonempty C := ⟨c⟩
    haveI : Nonempty Cd := ⟨S.bad⟩
    choose! r hr1 hr2 m hr3 using fun i (hi : i ∈ I) => hi
    choose! r' b hb1 hb2 hb3 hb4 hb5 using fun i (hi : i ∈ I) => trunc h0 hl (hr1 i hi)
    choose! n0 k0 hnk using fun i (hi : i ∈ I) => hB (b i) (hb2 i hi)
    obtain ⟨⟨⟨n1, k1⟩, m1⟩, hI'⟩ := unc_fib hI fun i => ((n0 i, k0 i), m i)
    set d := dd n1 k1
    have h0d : c0 ≤ d := ht1 _ _
    have hd : d < c := ht2 _ _
    let T : ℕ → Set Cd := fun n => {q | ∃ w, S.Vl c w ∧ S.Le d q w ∧
      frc (S.Le c) w (fun G => n ∈ P G) ∧ m1 ≤ n}
    have hdec : ∀ n, Dec (S.Le d) fun G => n ∈ {n | ∃ q ∈ T n, q ∈ G} := fun n => Dec.op _
    refine hI' ((ih d h0d hd (fun G => {n | ∃ q ∈ T n, q ∈ G}) hdec).mono ?_)
    rintro i ⟨hi, hi'⟩
    simp only [Prod.mk.injEq] at hi'
    obtain ⟨⟨e1, e2⟩, e3⟩ := hi'
    have hbd : S.Bd d (r' i) := fun e he => hb3 i hi e (le_trans (by
      have := (hnk i hi).le; rw [e1, e2] at this; exact this) he)
    have hv : S.Vl c (r' i) := (le_def.1 (hb4 i hi)).1
    refine ⟨r' i, hv.mono hd.le, frc_all fun N => ?_, 0, frc_all fun n => ?_⟩
    · by_contra hcon
      obtain ⟨v, h1, h2⟩ := not_frc (ppo d) (Dec.ex fun n => (Dec.cst (N ≤ n)).and (ppo d) (hdec n))
        (le_self.2 (hv.mono hd.le)) hcon
      obtain ⟨x, h3, h4⟩ := am hd.le hv h1
      have h5 : frc (S.Le c) x fun G => ∃ n, max N m1 ≤ n ∧ n ∈ P G := by
        filter_upwards [(hr2 i hi).mono ((po c).tr h3 (hb4 i hi))] with G h h' using h h' _
      obtain ⟨y, n, h6, h7⟩ := ex_of_frc (ppo c) ((po c).l h3)
        (fun n => (Dec.cst (max N m1 ≤ n)).and (ppo c) (hP n)) h5
      have hyv := (le_def.1 h6).1
      obtain ⟨G, g1, g2, g3, g3'⟩ := rs (po c) (h7.and (frc_up hd.le (h2.mono
        ((po d).tr (h6.mono hd.le) h4)))) ((po c).l h6)
      have hn := (g3 g2).1
      refine g3' g2 ⟨n, (le_max_left _ _).trans hn, y, ⟨y, hyv, le_self.2 (hyv.mono hd.le),
        h7.mono' fun _ h => h.2, (le_max_right _ _).trans hn⟩, mem_up hd.le g1 g2⟩
    · by_contra hcon
      obtain ⟨v, h1, h2⟩ := not_frc (ppo d) ((hdec n).imp (ppo d) ((Dec.cst (0 ≤ n)).imp (ppo d)
        (hA.dec d h0d i n))) (le_self.2 (hv.mono hd.le)) hcon
      have h3 : frc (S.Le d) v fun G => ∃ q ∈ T n, q ∈ G := h2.mono' fun G h => by
        by_contra h'; exact h fun h'' => absurd h'' h'
      obtain ⟨q, ⟨w, hw1, hw2, hw3, hw4⟩, v', h4, h5⟩ := cmp_of_frc (ppo d) ((po d).l h1) h3
      obtain ⟨x, h6, h7⟩ := am hd.le hw1 ((po d).tr h5 hw2)
      have h8 : S.Le c x (r' i) := bd_le (le_def.1 h6).1 hbd
        ((po d).tr h7 ((po d).tr h4 h1))
      obtain ⟨G, g1, g2, ⟨⟨g3, g4⟩, g5⟩⟩ := rs (po c) (((hr3 i hi).mono ((po c).tr h8 (hb4 i hi))).and
        (hw3.mono h6) |>.and (frc_up hd.le (h2.mono ((po d).tr h7 h4)))) ((po c).l h6)
      refine g5 g2 fun _ _ => ?_
      rw [hA.up c d h0d hd.le G g1]
      exact g3 g2 n (g4 g2) (by rw [e3]; exact hw4)

end Sys
end QB
namespace QB
open Filter Set
namespace Sys
variable {C Cd Z X : Type} [LinearOrder C] [WellFoundedLT C] {S : Sys C Cd Z X} [Countable Z]
variable {Θ : Type}

/-- the closure property of the ideals -/
def Clo (S : Sys C Cd Z X) (d : C) : Prop := ∀ e G (J : ℕ → Set Z) (J0 : Set Z), J0 ∈ S.Sp d e G →
  (∀ n, J n ∈ S.Sp d e G) → (∀ z, ∃ N, ∀ n, N ≤ n → (z ∈ J n ↔ z ∈ J0)) →
  (J0 ∪ ⋃ n, J n) ∈ S.Sp d e G

/-- pointwise choice of a convergent sequence -/
theorem sel {I : Type} (g : I → ℕ) (hg : Function.Injective g) (en : Z → ℕ) (good : ℕ → I → Prop)
    (J : I → Set Z) (J0 : Set Z)
    (h : ∀ l, ∃ N, ∀ n, N ≤ n → ∃ i, good n i ∧ ∀ z, en z < l → (z ∈ J i ↔ z ∈ J0)) :
    let ag := fun n l i => good n i ∧ ∀ z, en z < l → (z ∈ J i ↔ z ∈ J0)
    let Sel := fun n l i => ag n l i ∧ (∀ i', g i' < g i → ¬ ag n l i') ∧ l ≤ n ∧
      ∀ l', l < l' → l' ≤ n → ∀ i', ¬ ag n l' i'
    ∃ (J' : ℕ → Set Z), (∀ n, J' n = J0 ∨ ∃ i, good n i ∧ J' n = J i) ∧
      (∀ z, ∃ N, ∀ n, N ≤ n → (z ∈ J' n ↔ z ∈ J0)) ∧
      (∀ z, (z ∈ J0 ∪ ⋃ n, J' n) ↔ z ∈ J0 ∨ ∃ n l i, Sel n l i ∧ z ∈ J i) ∧
      ∃ N, ∀ n, N ≤ n → ∃ i, good n i ∧ J i ⊆ J0 ∪ ⋃ n, J' n := by
  classical
  intro ag Sel
  have huniq : ∀ n l i l' i', Sel n l i → Sel n l' i' → l = l' ∧ i = i' := by
    intro n l i l' i' h1 h2
    have hl : l = l' := by
      rcases lt_trichotomy l l' with h | h | h
      · exact absurd h2.1 (h1.2.2.2 l' h h2.2.2.1 i')
      · exact h
      · exact absurd h1.1 (h2.2.2.2 l h h1.2.2.1 i)
    subst hl
    refine ⟨rfl, hg ?_⟩
    rcases lt_trichotomy (g i) (g i') with h | h | h
    · exact absurd h1.1 (h2.2.1 i h)
    · exact h
    · exact absurd h2.1 (h1.2.1 i' h)
  have hex : ∀ n l i, l ≤ n → ag n l i → ∃ l' i', l ≤ l' ∧ Sel n l' i' := by
    intro n l i hl h1
    let Q : ℕ → Prop := fun l => ∃ i, ag n l i
    have hQ : Q (Nat.findGreatest Q n) := Nat.findGreatest_spec (P := Q) hl ⟨i, h1⟩
    have hle : l ≤ Nat.findGreatest Q n := Nat.le_findGreatest hl ⟨i, h1⟩
    obtain ⟨i0, hi0⟩ := hQ
    let R : ℕ → Prop := fun k => ∃ i, g i = k ∧ ag n (Nat.findGreatest Q n) i
    have hR : ∃ k, R k := ⟨_, i0, rfl, hi0⟩
    obtain ⟨i1, h2, h3⟩ := Nat.find_spec hR
    refine ⟨_, i1, hle, h3, fun i' h4 h5 => ?_, Nat.findGreatest_le _, fun l' h4 h5 i' h6 => ?_⟩
    · exact Nat.find_min hR (h2 ▸ h4) ⟨i', rfl, h5⟩
    · exact Nat.findGreatest_is_greatest h4 h5 ⟨i', h6⟩
  let J' : ℕ → Set Z := fun n => if h : ∃ l i, Sel n l i then J h.choose_spec.choose else J0
  have hJ' : ∀ n l i, Sel n l i → J' n = J i := by
    intro n l i h1
    have h2 : ∃ l i, Sel n l i := ⟨l, i, h1⟩
    simp only [J', h2, dif_pos]
    rw [(huniq _ _ _ _ _ h2.choose_spec.choose_spec h1).2]
  have hJ0 : ∀ n, (¬ ∃ l i, Sel n l i) → J' n = J0 := fun n h => by simp only [J', h, dif_neg, not_false_iff]
  refine ⟨J', fun n => ?_, fun z => ?_, fun z => ?_, ?_⟩
  · by_cases h1 : ∃ l i, Sel n l i
    · obtain ⟨l, i, h1⟩ := h1
      exact Or.inr ⟨i, h1.1.1, hJ' _ _ _ h1⟩
    · exact Or.inl (hJ0 n h1)
  · obtain ⟨N, hN⟩ := h (en z + 1)
    refine ⟨max N (en z + 1), fun n hn => ?_⟩
    obtain ⟨i, hi⟩ := hN n ((le_max_left _ _).trans hn)
    obtain ⟨l', i', h1, h2⟩ := hex n _ i ((le_max_right _ _).trans hn) hi
    rw [hJ' _ _ _ h2]; exact h2.1.2 z h1
  · constructor
    · rintro (h1 | h1)
      · exact Or.inl h1
      · obtain ⟨n, hn⟩ := mem_iUnion.1 h1
        by_cases h2 : ∃ l i, Sel n l i
        · obtain ⟨l, i, h2⟩ := h2
          rw [hJ' _ _ _ h2] at hn; exact Or.inr ⟨n, l, i, h2, hn⟩
        · rw [hJ0 n h2] at hn; exact Or.inl hn
    · rintro (h1 | ⟨n, l, i, h1, h2⟩)
      · exact Or.inl h1
      · refine Or.inr (mem_iUnion.2 ⟨n, ?_⟩); rw [hJ' _ _ _ h1]; exact h2
  · obtain ⟨N, hN⟩ := h 0
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨i, hi⟩ := hN n hn
    obtain ⟨l', i', h1, h2⟩ := hex n _ i (Nat.zero_le _) hi
    refine ⟨i', h2.1.1, fun z hz => Or.inr (mem_iUnion.2 ⟨n, ?_⟩)⟩
    rw [hJ' _ _ _ h2]; exact hz

theorem hsucc {c0 c d : C} {A : Θ → Set Cd → Set ℕ} (hA : Fam S c0 A) (h0 : c0 ≤ d)
    (hd : d < c) (hcd : ∀ e < c, e ≤ d) (hC : Clo S d) (ih : HH S A d) : HH S A c := by
  classical
  intro P hP
  by_contra hI
  set I := {i | ∃ r, S.Vl c r ∧ frc (S.Le c) r (fun G => ∀ N, ∃ n, N ≤ n ∧ n ∈ P G) ∧
      ∃ m, frc (S.Le c) r fun G => ∀ n, n ∈ P G → m ≤ n → n ∈ A i G}
  haveI : Nonempty Cd := ⟨S.bad⟩
  haveI : Nonempty Θ := by
    by_contra h
    exact hI (by rw [Set.eq_empty_of_forall_notMem (s := I) fun x _ => h ⟨x⟩]; exact countable_empty)
  choose! r hr1 hr2 m hr3 using fun i (hi : i ∈ I) => hi
  obtain ⟨⟨E, m1⟩, hI1⟩ := unc_fib hI fun i => (S.E (r i) d, m i)
  set I1 := {i ∈ I | (S.E (r i) d, m i) = (E, m1)}
  have hEm : ∀ i ∈ I1, S.E (r i) d = E ∧ m i = m1 := fun i hi => by simpa using hi.2
  obtain ⟨en, hen⟩ := exists_injective_nat Z
  let J : Θ → Set Cd → Set Z := fun i G => nm (S.J (r i) d) G
  let st : Θ → ℕ × Finset Z → Set Cd → Prop := fun i σ G => ∀ z, en z < σ.1 → (z ∈ J i G ↔ z ∈ σ.2)
  have hJd : ∀ i z, Dec (S.Le d) fun G => z ∈ J i G := fun i z => dec_nm _ z
  have hst : ∀ i σ, Dec (S.Le d) (st i σ) := fun i σ =>
    Dec.all (ppo d) fun z => (Dec.cst _).imp (ppo d) ((hJd i z).iff (ppo d) (Dec.cst _))
  let φ : Θ → ℕ × Finset Z → ℕ → Set Cd → Prop := fun i σ n G => r i ∈ G ∧ st i σ G ∧ n ∉ A i G
  have hφ : ∀ i σ n, Dec (S.Le d) (φ i σ n) := fun i σ n =>
    (Dec.mem _).and (ppo d) ((hst i σ).and (ppo d) ((hA.dec d h0 i n).not (ppo d)))
  let T : ℕ × Finset Z → ℕ → Set Cd := fun σ n => {q | ∃ i ∈ I1, frc (S.Le d) q (φ i σ n)}
  let Zs : ℕ × Finset Z → Set Cd → Set ℕ := fun σ G => {n | ¬ ∃ q ∈ T σ n, q ∈ G}
  have hZ : ∀ σ n, Dec (S.Le d) fun G => n ∈ Zs σ G := fun σ n => (Dec.op (T σ n)).not (ppo d)
  have hTo : ∀ i ∈ I1, ∀ᶠ G in ae (S.Le d), ∀ σ n, φ i σ n G → ∃ q ∈ T σ n, q ∈ G := by
    intro i hi
    refine eventually_countable_forall.2 fun σ => eventually_countable_forall.2 fun n => ?_
    filter_upwards [(hφ i σ n).frc_ae (ppo d)] with G h1 h2
    obtain ⟨q, hq, h3⟩ := h1 h2
    exact ⟨q, ⟨i, hi, h3⟩, hq⟩
  obtain ⟨I0, hI0, hI0c, hI0T⟩ : ∃ I0 ⊆ I1, I0.Countable ∧
      ∀ᶠ G in ae (S.Le d), ∀ σ n, (∃ q ∈ T σ n, q ∈ G) → ∃ i ∈ I0, φ i σ n G := by
    choose T0 h1 h2 h3 using fun (x : (ℕ × Finset Z) × ℕ) => pre (ppo (S := S) d) (T x.1 x.2)
    choose! f hf1 hf2 using fun (x : (ℕ × Finset Z) × ℕ) q (hq : q ∈ T0 x) => h1 x hq
    refine ⟨⋃ x, f x '' T0 x, iUnion_subset fun x => ?_, countable_iUnion fun x => (h2 x).image _, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩; exact hf1 x q hq
    · have h4 : ∀ x, ∀ᶠ G in ae (S.Le d), ∀ q ∈ T0 x, q ∈ G → φ (f x q) x.1 x.2 G := fun x =>
        (eventually_countable_ball (h2 x)).2 fun q hq => hf2 x q hq
      filter_upwards [eventually_countable_forall.2 h3, eventually_countable_forall.2 h4]
        with G h5 h6 σ n h7
      obtain ⟨q, hq, hqG⟩ := h5 (σ, n) h7
      exact ⟨_, mem_iUnion.2 ⟨(σ, n), q, hq, rfl⟩, h6 (σ, n) q hq hqG⟩
  have claim : ∃ i ∈ I1, ∃ q, S.Le d q (r i) ∧ frc (S.Le d) q fun G =>
      ∀ σ, ¬ (st i σ G ∧ ∀ N, ∃ n, N ≤ n ∧ n ∈ Zs σ G) := by
    by_contra hcon
    have : ∀ i ∈ I1, ∃ q σ, S.Le d q (r i) ∧ frc (S.Le d) q fun G =>
        st i σ G ∧ ∀ N, ∃ n, N ≤ n ∧ n ∈ Zs σ G := by
      intro i hi
      have hd1 : ∀ σ, Dec (S.Le d) fun G => st i σ G ∧ ∀ N, ∃ n, N ≤ n ∧ n ∈ Zs σ G := fun σ =>
        (hst i σ).and (ppo d) (dec_inf (hZ σ))
      have hv := le_self.2 ((hr1 i hi.1).mono hd.le)
      have h1 : ¬ frc (S.Le d) (r i) fun G =>
          ∀ σ, ¬ (st i σ G ∧ ∀ N, ∃ n, N ≤ n ∧ n ∈ Zs σ G) := fun h => hcon ⟨i, hi, r i, hv, h⟩
      obtain ⟨q, h2, h3⟩ := not_frc (ppo d) (Dec.all (ppo d) fun σ => (hd1 σ).not (ppo d)) hv h1
      obtain ⟨q', σ, h4, h5⟩ := ex_of_frc (ppo d) ((po d).l h2) hd1 (h3.mono' fun G h => by
        by_contra h'; push Not at h'; exact h fun σ hσ => by
          obtain ⟨N, hN⟩ := h' σ hσ.1
          obtain ⟨n, hn, hn'⟩ := hσ.2 N
          exact hN n hn hn')
      exact ⟨q', σ, (po d).tr h4 h2, h5⟩
    choose! q σ hq1 hq2 using this
    obtain ⟨σ0, hI2⟩ := unc_fib hI1 σ
    refine hI2 ((ih (Zs σ0) (hZ σ0)).mono ?_)
    rintro i ⟨hi, rfl⟩
    refine ⟨q i, le_self.1 ((po d).l (hq1 i hi)), (hq2 i hi).mono' fun _ h => h.2, 0, ?_⟩
    filter_upwards [hq2 i hi, hTo i hi, ae_fl] with G h1 h2 h3 h4 n hn _
    by_contra h5
    exact hn (h2 _ _ ⟨h3.up _ h4 _ (hq1 i hi), (h1 h4).1, h5⟩)
  obtain ⟨i0, hi0, q, hq1, hq2⟩ := claim
  haveI : Countable I0 := hI0c.to_subtype
  obtain ⟨g, hg⟩ := exists_injective_nat I0
  let good : ℕ → I0 → Set Cd → Prop := fun n i G => r i ∈ G ∧ n ∉ A i G
  let ag : ℕ → ℕ → I0 → Set Cd → Prop := fun n l i G => good n i G ∧
    ∀ z, en z < l → (z ∈ J i G ↔ z ∈ J i0 G)
  have hgood : ∀ n i, Dec (S.Le d) (good n i) := fun n i =>
    (Dec.mem _).and (ppo d) ((hA.dec d h0 i n).not (ppo d))
  have hag : ∀ n l i, Dec (S.Le d) (ag n l i) := fun n l i => (hgood n i).and (ppo d)
    (Dec.all (ppo d) fun z => (Dec.cst _).imp (ppo d) ((hJd i z).iff (ppo d) (hJd i0 z)))
  let Sel : ℕ → ℕ → I0 → Set Cd → Prop := fun n l i G => ag n l i G ∧
    (∀ i', g i' < g i → ¬ ag n l i' G) ∧ l ≤ n ∧ ∀ l', l < l' → l' ≤ n → ∀ i', ¬ ag n l' i' G
  have hSel : ∀ n l i, Dec (S.Le d) (Sel n l i) := fun n l i => (hag n l i).and (ppo d)
    ((Dec.all (ppo d) fun i' => (Dec.cst _).imp (ppo d) ((hag n l i').not (ppo d))).and (ppo d)
      ((Dec.cst _).and (ppo d) (Dec.all (ppo d) fun l' => (Dec.cst _).imp (ppo d)
        ((Dec.cst _).imp (ppo d) (Dec.all (ppo d) fun i' => (hag n l' i').not (ppo d))))))
  let Js : Set Cd → Set Z := fun G => {z | z ∈ J i0 G ∨ ∃ n l i, Sel n l i G ∧ z ∈ J i G}
  have hJs : ∀ z, Dec (S.Le d) fun G => z ∈ Js G := fun z => (hJd i0 z).or
    (Dec.ex fun n => Dec.ex fun l => Dec.ex fun i => (hSel n l i).and (ppo d) (hJd i z))
  obtain ⟨js, hjs⟩ := name (ppo (S := S) d) hJs S.bad fun h => S.bad_ok (le_self.1 h).1
  have main : ∀ᶠ G in ae (S.Le d), q ∈ G → nm js G = Js G ∧ ∃ J' : ℕ → Set Z,
      (∀ n, J' n = J i0 G ∨ ∃ i, good n i G ∧ J' n = J i G) ∧
      (∀ z, ∃ N, ∀ n, N ≤ n → (z ∈ J' n ↔ z ∈ J i0 G)) ∧
      (Js G = J i0 G ∪ ⋃ n, J' n) ∧
      ∃ N, ∀ n, N ≤ n → ∃ i, good n i G ∧ J i G ⊆ Js G := by
    filter_upwards [hq2, hI0T, hjs] with G h1 h2 h3 h4
    have h5 : ∀ l, ∃ N, ∀ n, N ≤ n → ∃ i : I0, good n i G ∧
        ∀ z, en z < l → (z ∈ J i G ↔ z ∈ J i0 G) := by
      intro l
      have hfin : {z | en z < l ∧ z ∈ J i0 G}.Finite :=
        Set.Finite.subset ((Set.finite_Iio l).preimage hen.injOn) fun z hz => hz.1
      let σ : ℕ × Finset Z := (l, hfin.toFinset)
      have hσ : ∀ z, en z < l → (z ∈ σ.2 ↔ z ∈ J i0 G) := fun z hz => by simp [σ, hz]
      have h6 := h1 h4 σ
      have h7 : ¬ ∀ N, ∃ n, N ≤ n ∧ n ∈ Zs σ G := fun h => h6 ⟨fun z hz => (hσ z hz).symm, h⟩
      push Not at h7
      obtain ⟨N, hN⟩ := h7
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨i, hi, h8, h9, h10⟩ := h2 σ n (not_not.1 (hN n hn))
      exact ⟨⟨i, hi⟩, ⟨h8, h10⟩, fun z hz => (h9 z hz).trans (hσ z hz)⟩
    obtain ⟨J', a1, a2, a3, a4⟩ := sel g hg en (fun n i => good n i G) (fun i : I0 => J i G) (J i0 G) h5
    have h8 : Js G = J i0 G ∪ ⋃ n, J' n := by ext z; exact (a3 z).symm
    refine ⟨by ext z; exact (h3 z).symm, J', a1, a2, h8, ?_⟩
    rw [h8]; exact a4
  have hE0 := hEm i0 hi0
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ := ext1 (c := c) hd (hr1 i0 hi0.1) hq1 (S.E (r i0) d) js
    (Finset.Subset.refl _) (by
      filter_upwards [main] with G h1 h2
      obtain ⟨h3, -⟩ := h1 h2
      exact ⟨by rw [h3]; exact fun z hz => Or.inl hz, fun _ h h' => absurd h h'⟩) (by
      intro e
      have h1 : ∀ᶠ G in ae (S.Le d), ∀ i : I0, r i ∈ G → J i G ∈ S.Sp d e G :=
        eventually_countable_forall.2 fun i => (hr1 i (hI0 i.2).1).2 d hd e
      filter_upwards [main, h1, (hr1 i0 hi0.1).2 d hd e, ae_fl] with G h2 h3 h4 h5 h6
      obtain ⟨h7, J', a1, a2, a3, -⟩ := h2 h6
      rw [h7, a3]
      have h8 := h4 (h5.up _ h6 _ hq1)
      refine hC e G J' _ h8 (fun n => ?_) a2
      rcases a1 n with h | ⟨i, hi, h⟩
      · rw [h]; exact h8
      · rw [h]; exact h3 i hi.1)
  -- decide the bound
  let ψ : ℕ → I0 → Set Cd → Prop := fun n i G => good n i G ∧ ∀ z, z ∈ J i G → z ∈ nm js G
  have hψ : ∀ n i, Dec (S.Le d) (ψ n i) := fun n i => (hgood n i).and (ppo d)
    (Dec.all (ppo d) fun z => (hJd i z).imp (ppo d) (dec_nm js z))
  have h1 : frc (S.Le d) u fun G => ∃ N, ∀ n, N ≤ n → ∃ i, ψ n i G := by
    filter_upwards [main, ae_fl] with G h2 h3 h4
    obtain ⟨h6, J', -, -, -, N, hN⟩ := h2 (h3.up _ h4 _ hu2)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨i, hi, h7⟩ := hN n hn
    exact ⟨i, hi, fun z hz => by rw [h6]; exact h7 hz⟩
  obtain ⟨u1, N, hu5, hu6⟩ := ex_of_frc (ppo d) ((po d).l hu2) (fun N => Dec.all (ppo d) fun n =>
    (Dec.cst _).imp (ppo d) (Dec.ex fun i => hψ n i)) h1
  obtain ⟨x, hx1, hx2⟩ := am hd.le (le_def.1 hu1).1 hu5
  have h2 : frc (S.Le c) x fun G => ∃ n, max N m1 ≤ n ∧ n ∈ P G := by
    filter_upwards [(hr2 i0 hi0.1).mono ((po c).tr hx1 hu1)] with G h h' using h h' _
  obtain ⟨y, n, hy1, hy2⟩ := ex_of_frc (ppo c) ((po c).l hx1)
    (fun n => (Dec.cst (max N m1 ≤ n)).and (ppo c) (hP n)) h2
  have hn : max N m1 ≤ n := by
    obtain ⟨G, _, g2, g3⟩ := rs (po c) hy2 ((po c).l hy1)
    exact (g3 g2).1
  have h3 : frc (S.Le d) y fun G => ∃ i, ψ n i G :=
    (hu6.mono ((po d).tr (hy1.mono hd.le) hx2)).mono' fun G h => h n ((le_max_left _ _).trans hn)
  obtain ⟨v, i, hv1, hv2⟩ := ex_of_frc (ppo d) (((po c).l hy1).mono hd.le) (fun i => hψ n i) h3
  obtain ⟨_, rfl, v', hv3, hv4⟩ := cmp_of_frc (S := {r i}) (ppo d) ((po d).l hv1)
    (hv2.mono' fun G h => ⟨_, rfl, h.1.1⟩)
  obtain ⟨w, hw1, hw2⟩ := am hd.le (le_def.1 hy1).1 ((po d).tr hv3 hv1)
  have hwu : S.Le c w u := (po c).tr hw1 ((po c).tr hy1 hx1)
  have hiI := hI0 i.2
  have hw3 : S.Le c w (r i) := by
    have a1 := (le_def.1 ((po d).tr hw2 hv4))
    refine le_def.2 ⟨(le_def.1 hw1).1, hr1 i hiI.1, fun e he => ?_⟩
    rcases (hcd e he).lt_or_eq with h | rfl
    · exact a1.2.2 e h
    · have a2 := (le_def.1 hwu).2.2 e hd
      have a3 : S.E (r i) e = S.E u e := by rw [(hEm i hiI).1, hu3, hE0.1]
      refine ⟨a3 ▸ a2.1, ?_⟩
      filter_upwards [a2.2, hv2.mono ((po e).tr hw2 hv3)] with G b1 b2 b3
      have b4 := b1 b3
      have b5 := (b2 b3).2
      rw [hu4] at b4
      exact ⟨fun z hz => b4.1 (b5 z hz), fun z hz hz' hz'' => b4.2 z hz (a3 ▸ hz') (b5 z hz'')⟩
  obtain ⟨G, g1, g2, ⟨g3, g4⟩, g5⟩ := rs (po c) (((hr3 i hiI.1).mono hw3).and (hy2.mono hw1) |>.and
    (frc_up hd.le (hv2.mono ((po d).tr hw2 hv3)))) ((po c).l hw1)
  have g6 := (g5 g2).1.2
  rw [hA.up c d h0 hd.le G g1] at g6
  exact g6 (g3 g2 n (g4 g2).2 (by rw [(hEm i hiI).2]; exact (le_max_right _ _).trans hn))

/-- The property goes through the whole iteration. -/
theorem hall {c0 : C} {A : Θ → Set Cd → Set ℕ} (hA : Fam S c0 A) (hC : ∀ d, c0 ≤ d → Clo S d)
    (h0 : HH S A c0) (c : C) : c0 ≤ c → HH S A c := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro hc
    rcases hc.eq_or_lt with rfl | hc
    · exact h0
    by_cases h : ∀ d < c, ∃ e < c, d < e
    · exact hlim hA hc h fun d h1 h2 => ih d h2 h1
    · push Not at h
      obtain ⟨d, hd, h1⟩ := h
      exact hsucc hA (h1 c0 hc) hd h1 (hC d (h1 c0 hc)) (ih d hd (h1 c0 hc))

end Sys
end QB
namespace QB
open Filter Set

/-- stems `(E, N, k)` of the last forcing -/
abbrev St : Type := Finset (ℕ × ℕ) × ℕ × ℕ
abbrev ZZ : Type := ℕ × (ℕ × Finset ℕ) × St

/-- the finite set `t'.1` extends `t.1` and new elements in the first `N` columns avoid `α` and `k` -/
def Obs (α : Set ℕ) (e : Set (ℕ × ℕ)) (t : St) : Prop :=
  (t.1 : Set (ℕ × ℕ)) ⊆ e ∧ ∀ w ∈ e, w ∉ t.1 → w.1 < t.2.1 → w.2 ∉ α ∧ t.2.2 ≤ w.2
def Ob (α : Set ℕ) (t' t : St) : Prop := t.2.1 ≤ t'.2.1 ∧ t.2.2 ≤ t'.2.2 ∧ Obs α t'.1 t
/-- `β ⊆ α` up to `k` -/
def Up (β α : Set ℕ) (k : ℕ) : Prop := ∀ w ∈ β, w ∈ α ∨ w < k

theorem Ob.rfl {α : Set ℕ} {t : St} : Ob α t t := ⟨le_rfl, le_rfl, Subset.rfl, fun _ h h' => absurd h h'⟩
theorem Up.rfl {α : Set ℕ} {k : ℕ} : Up α α k := fun _ h => Or.inl h
theorem Up.mono {α β : Set ℕ} {k l : ℕ} (h : Up β α k) (hk : k ≤ l) : Up β α l :=
  fun w hw => (h w hw).imp_right fun h => h.trans_le hk
theorem Up.trans {α β γ : Set ℕ} {k l : ℕ} (h : Up γ β k) (h' : Up β α l) (hk : k ≤ l) : Up γ α l :=
  fun w hw => (h w hw).elim (h' w) fun h => Or.inr (h.trans_le hk)
theorem Up.empty {α : Set ℕ} {k : ℕ} : Up ∅ α k := fun _ h => absurd h (notMem_empty _)

theorem Obs.trans {α β : Set ℕ} {e : Set (ℕ × ℕ)} {t' t : St} (h : Ob β t' t) (h' : Obs α e t')
    (hu : Up β α t'.2.2) : Obs β e t := by
  refine ⟨h.2.2.1.trans h'.1, fun w hw hw' hn => ?_⟩
  by_cases h1 : w ∈ t'.1
  · exact h.2.2.2 w h1 hw' hn
  · obtain ⟨h2, h3⟩ := h'.2 w hw h1 (hn.trans_le h.1)
    exact ⟨fun h4 => (hu _ h4).elim h2 (not_lt.2 h3), h.2.1.trans h3⟩
theorem Ob.trans {α β : Set ℕ} {t'' t' t : St} (h : Ob β t' t) (h' : Ob α t'' t')
    (hu : Up β α t'.2.2) : Ob β t'' t :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h hu⟩
theorem Ob.tr {α : Set ℕ} {t'' t' t : St} (h : Ob α t' t) (h' : Ob α t'' t') : Ob α t'' t :=
  h.trans h' Up.rfl
theorem Ob.weak {α β : Set ℕ} {t' t : St} (h : Ob α t' t) (hu : Up β α t.2.2) : Ob β t' t :=
  Ob.rfl.trans h hu
theorem Obs.weak {α β : Set ℕ} {e : Set (ℕ × ℕ)} {t : St} (h : Obs α e t) (hu : Up β α t.2.2) :
    Obs β e t := Obs.trans Ob.rfl h hu

open Classical in
noncomputable def ini (y : Set ℕ) (m : ℕ) : ℕ × Finset ℕ := (m, (Finset.range m).filter (· ∈ y))

theorem ini_res {y : Set ℕ} {m m' : ℕ} (h : m ≤ m') : (ini y m).2 = (ini y m').2.filter (· < m) := by
  classical
  ext w; simp only [ini, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1.trans_le h, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

def Hy (b α : Set ℕ) (Q : St → Prop) (t : St) : Prop :=
  Up b α t.2.2 ∧ ¬ ∃ t'', Ob α t'' t ∧ Q t''

theorem Hy.pers {b α : Set ℕ} {Q : St → Prop} {t t' : St} (h : Hy b α Q t) (h' : Ob α t' t) :
    Hy b α Q t' :=
  ⟨h.1.mono h'.2.1, fun ⟨t'', h1, h2⟩ => h.2 ⟨t'', h'.tr h1, h2⟩⟩

/-- the ideals of the iteration -/
def Id (b α y : Set ℕ) (Q : St → Prop) : Set (Set ZZ) := {J |
  (∀ n m s m' s' t t', (n, (m', s'), t') ∈ J → m ≤ m' → s = s'.filter (· < m) → Ob b t' t →
    (n, (m, s), t) ∈ J) ∧
  ∀ n t, Hy b α Q t → ∃ t' m, Ob α t' t ∧ (n, ini y m, t') ∉ J}

theorem Id.mono {b α y : Set ℕ} {Q : St → Prop} {J : Set ZZ} (hJ : J ∈ Id b α y Q) {n m m' : ℕ}
    {t t' : St} (hy : Hy b α Q t) (h : (n, ini y m, t) ∉ J) (hm : m ≤ m') (ht : Ob α t' t) :
    (n, ini y m', t') ∉ J := fun h' => h (hJ.1 n m _ m' _ t t' h' hm (ini_res hm) (ht.weak hy.1))

theorem Id.empty (b α y : Set ℕ) (Q : St → Prop) : ∅ ∈ Id b α y Q :=
  ⟨fun _ _ _ _ _ _ _ h => absurd h (notMem_empty _), fun _ t _ => ⟨t, 0, Ob.rfl, notMem_empty _⟩⟩

theorem Id.clo {b α y : Set ℕ} {Q : St → Prop} (J : ℕ → Set ZZ) (J0 : Set ZZ)
    (h0 : J0 ∈ Id b α y Q) (h : ∀ n, J n ∈ Id b α y Q)
    (hl : ∀ z, ∃ N, ∀ n, N ≤ n → (z ∈ J n ↔ z ∈ J0)) : (J0 ∪ ⋃ n, J n) ∈ Id b α y Q := by
  refine ⟨fun n m s m' s' t t' h1 h2 h3 h4 => ?_, fun n t ht => ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl (h0.1 n m s m' s' t t' h1 h2 h3 h4)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact Or.inr (mem_iUnion.2 ⟨i, (h i).1 n m s m' s' t t' hi h2 h3 h4⟩)
  · obtain ⟨t0, m0, h1, h2⟩ := h0.2 n t ht
    obtain ⟨N, hN⟩ := hl (n, ini y m0, t0)
    have key : ∀ M, ∃ t' m, m0 ≤ m ∧ Ob α t' t0 ∧ ∀ i < M, (n, ini y m, t') ∉ J i := by
      intro M
      induction M with
      | zero => exact ⟨t0, m0, le_rfl, Ob.rfl, by simp⟩
      | succ M ih =>
        obtain ⟨t1, m1, a1, a2, a3⟩ := ih
        have hy1 := ht.pers (h1.tr a2)
        obtain ⟨t2, m2, b1, b2⟩ := (h M).2 n t1 hy1
        refine ⟨t2, max m1 m2, a1.trans (le_max_left _ _), a2.tr b1, fun i hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Id.mono (h i) hy1 (a3 i hi) (le_max_left _ _) b1
        · exact Id.mono (h i) (hy1.pers b1) b2 (le_max_right _ _) Ob.rfl
    obtain ⟨t', m, a1, a2, a3⟩ := key N
    refine ⟨t', m, h1.tr a2, ?_⟩
    rintro (h5 | h5)
    · exact Id.mono h0 (ht.pers h1) h2 a1 a2 h5
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h5
      rcases lt_or_ge i N with hi' | hi'
      · exact a3 i hi' hi
      · exact Id.mono (h i) (ht.pers h1) (fun h6 => h2 ((hN i hi').1 h6)) a1 a2 hi

theorem Id.union {b α y : Set ℕ} {Q : St → Prop} {A B : Set ZZ} (hA : A ∈ Id b α y Q)
    (hB : B ∈ Id b α y Q) : A ∪ B ∈ Id b α y Q := by
  have h := Id.clo (fun n => if n = 0 then A else if n = 1 then B else ∅) ∅ (Id.empty b α y Q)
    (fun n => by
      split_ifs
      · exact hA
      · exact hB
      · exact Id.empty _ _ _ _)
    (fun z => ⟨2, fun n hn => by
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      simp [h0, h1]⟩)
  convert h using 1
  ext z; simp only [mem_union, mem_iUnion, mem_empty_iff_false, false_or]
  constructor
  · rintro (h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
  · rintro ⟨n, hn⟩
    split_ifs at hn
    · exact Or.inl hn
    · exact Or.inr hn
    · exact absurd hn (notMem_empty _)

/-- finitely many elements decide compatibility -/
theorem compat {α β : Set ℕ} {e : Set (ℕ × ℕ)} {t t0 : St} (h : Obs α e t) (h' : Obs β e t0) :
    ∃ t'', Ob α t'' t ∧ Ob β t'' t0 := by
  classical
  refine ⟨(t.1 ∪ t0.1, max t.2.1 t0.2.1, max t.2.2 t0.2.2), ⟨le_max_left _ _, le_max_left _ _, ?_, ?_⟩,
    ⟨le_max_right _ _, le_max_right _ _, ?_, ?_⟩⟩
  · simp
  · intro w hw hw' hn
    have : w ∈ t.1 ∪ t0.1 := hw
    rcases Finset.mem_union.1 this with h1 | h1
    · exact absurd h1 hw'
    · exact h.2 w (h'.1 h1) hw' hn
  · simp
  · intro w hw hw' hn
    have : w ∈ t.1 ∪ t0.1 := hw
    rcases Finset.mem_union.1 this with h1 | h1
    · exact h'.2 w (h.1 h1) hw' hn
    · exact absurd h1 hw'

/-- a stem which is long enough refutes every incompatible condition -/
theorem refute {α β : Set ℕ} {t t0 : St} (h : ¬ ∃ t'', Ob α t'' t ∧ Ob β t'' t0) :
    ∃ t', Ob α t' t ∧ ¬ ∃ t'', Ob ∅ t'' t' ∧ Ob β t'' t0 := by
  classical
  let M := t0.1.sup (fun w => w.1 + 1)
  let L := t0.1.sup (fun w => w.2 + 1)
  have hM : ∀ w ∈ t0.1, w.1 < M := fun w hw => Finset.le_sup (f := fun w : ℕ × ℕ => w.1 + 1) hw
  have hL : ∀ w ∈ t0.1, w.2 < L := fun w hw => Finset.le_sup (f := fun w : ℕ × ℕ => w.2 + 1) hw
  let t' : St := (t.1, max t.2.1 (max t0.2.1 M), max t.2.2 (max t0.2.2 L))
  have h1 : Ob α t' t := ⟨le_max_left _ _, le_max_left _ _, Subset.rfl, fun _ h h' => absurd h h'⟩
  refine ⟨t', h1, fun ⟨t'', h2, h3⟩ => h ⟨t', h1, ?_, ?_, fun w hw => ?_, fun w hw hw' hn => ?_⟩⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · by_contra hcon
    have h4 := (h2.2.2.2 w (h3.2.2.1 hw) hcon ((hM w hw).trans_le
      ((le_max_right _ _).trans (le_max_right _ _)))).2
    exact absurd ((hL w hw).trans_le ((le_max_right _ _).trans (le_max_right _ _))) (not_lt.2 h4)
  · exact h3.2.2.2 w (h2.2.2.1 hw) hw' hn

end QB
namespace QB
open Filter Set

theorem ae_dn {P : Type} {r : P → P → Prop} (hr : Po r) {φ : Set P → Prop}
    (h : ∀ p, r p p → ∃ q, r q p ∧ frc r q φ) : ∀ᶠ G in ae r, φ G := by
  have hD : Dn r {q | frc r q φ} := fun p hp => let ⟨q, h1, h2⟩ := h p hp; ⟨q, h2, h1⟩
  filter_upwards [ae_of_dn hD, ae_frc hr (φ := φ)] with G ⟨p, h1, h2⟩ h3
  exact h3 ⟨p, h2, h1⟩

namespace Sys
variable {C Cd Z X : Type} [LinearOrder C] [WellFoundedLT C] {S : Sys C Cd Z X}

theorem gs_up {c d x : C} (hx : x < d) (hd : d ≤ c) {G : Set Cd} (hG : Fl (S.Le c) G) :
    S.gs x (S.up d G) = S.gs x G := by
  ext z; constructor
  · rintro ⟨p, ⟨q, hq, h⟩, hz⟩; exact ⟨q, hq, ((le_def.1 h).2.2 x hx).1 hz⟩
  · rintro ⟨p, hp, hz⟩; exact ⟨p, mem_up hd hG hp, hz⟩

variable [Countable Z]

theorem Gfin {c d : C} (hd : d < c) (J : Set Cd → Set Z) (hJ : ∀ z, Dec (S.Le d) fun G => z ∈ J G)
    (h : ∀ e, ∀ᶠ G in ae (S.Le d), J G ∈ S.Sp d e G) :
    ∀ᶠ G in ae (S.Le c), (S.gs d G ∩ J (S.up d G)).Finite := by
  obtain ⟨j, hj⟩ := name (ppo (S := S) d) hJ S.bad fun h => S.bad_ok (le_self.1 h).1
  have hj' : ∀ᶠ G in ae (S.Le d), nm j G = J G := by
    filter_upwards [hj] with G h1; ext z; exact (h1 z).symm
  refine ae_dn (ppo c) fun p hp => ?_
  have hv := le_self.1 hp
  obtain ⟨q, h1, -, -, h4⟩ := ext1 hd hv (le_self.2 (hv.mono hd.le)) (S.E p d) (un (S.J p d) j)
    (Finset.Subset.refl _) (Eventually.of_forall fun G _ =>
      ⟨by rw [nm_un]; exact subset_union_left, fun _ h h' => absurd h h'⟩) (fun e => by
      filter_upwards [hv.2 d hd e, h e, hj'] with G a1 a2 a3 a4
      rw [nm_un, a3]; exact S.SpU _ _ _ _ _ (a1 a4) a2)
  refine ⟨q, h1, ?_⟩
  filter_upwards [gs_ae hd q, (tend hd.le).eventually hj'] with G a1 a2 a3
  refine (S.E q d).finite_toSet.subset fun z hz => ?_
  by_contra hcon
  refine a1 a3 z hz.1 hcon ?_
  rw [h4, nm_un, a2]; exact Or.inr hz.2

theorem Gpos {c d : C} (hd : d < c) (e : X) {θ : Z → Set Cd → Prop} (hθ : ∀ z, Dec (S.Le d) (θ z))
    (h : ∀ᶠ G in ae (S.Le d), ∀ J ∈ S.Sp d e G, ∃ z, z ∉ J ∧ θ z G) :
    ∀ᶠ G in ae (S.Le c), ∃ z ∈ S.gs d G, θ z (S.up d G) := by
  classical
  refine ae_dn (ppo c) fun p hp => ?_
  have hv := le_self.1 hp
  have h1 : frc (S.Le d) p fun G => ∃ z, z ∉ nm (S.J p d) G ∧ θ z G := by
    filter_upwards [h, hv.2 d hd e] with G a1 a2 a3 using a1 _ (a2 a3)
  obtain ⟨q, z, h2, h3⟩ := ex_of_frc (ppo d) (le_self.2 (hv.mono hd.le))
    (fun z => ((dec_nm _ z).not (ppo d)).and (ppo d) (hθ z)) h1
  obtain ⟨u, h4, h5, h6, -⟩ := ext1 hd hv h2 (insert z (S.E p d)) (S.J p d) (Finset.subset_insert _ _)
    (h3.mono' fun G a => ⟨Subset.rfl, fun z' b1 b2 => by
      rcases Finset.mem_insert.1 b1 with rfl | b1
      · exact a.1
      · exact absurd b1 b2⟩) fun e => (hv.2 d hd e).mono h2
  refine ⟨u, h4, ?_⟩
  filter_upwards [frc_up hd.le (h3.mono h5)] with G a1 a2
  exact ⟨z, ⟨u, a2, h6 ▸ Finset.mem_insert_self _ _⟩, (a1 a2).2⟩

theorem neg1 {c d : C} (hd : d < c) {z : Z} (hz : ∀ e G, {z} ∈ S.Sp d e G) {p q : Cd}
    (hp : S.Vl c p) (hq : S.Le d q p) (hE : z ∉ S.E p d) :
    ∃ u, S.Le c u p ∧ S.Le d u q ∧ frc (S.Le c) u fun G => z ∉ S.gs d G := by
  classical
  obtain ⟨o, ho⟩ := exists_one S
  let j : Z → ℕ → Cd := fun z' _ => if z' = z then o else S.bad
  have hj : ∀ᶠ G in ae (S.Le d), nm j G = {z} := by
    have h1 : Dn (S.Le d) (univ : Set Cd) := fun p hp => ⟨p, trivial, hp⟩
    filter_upwards [ae_fl, ae_of_dn h1] with G h2 ⟨p, h3, _⟩
    ext z'; constructor
    · rintro ⟨k, hk⟩
      by_contra h
      simp only [j, if_neg (show ¬ z' = z from h)] at hk
      exact S.bad_ok (le_self.1 (h2.val _ hk)).1
    · rintro rfl
      exact ⟨0, by simpa [j] using h2.up _ h3 _ (ho _ _ (le_self.1 (h2.val _ h3)))⟩
  obtain ⟨u, h1, h2, h3, h4⟩ := ext1 hd hp hq (S.E p d) (un (S.J p d) j) (Finset.Subset.refl _)
    (Eventually.of_forall fun G _ =>
      ⟨by rw [nm_un]; exact subset_union_left, fun _ h h' => absurd h h'⟩) (fun e => by
      filter_upwards [(hp.2 d hd e).mono hq, hj] with G a1 a3 a4
      rw [nm_un, a3]; exact S.SpU _ _ _ _ _ (a1 a4) (hz _ _))
  refine ⟨u, h1, h2, ?_⟩
  filter_upwards [gs_ae hd u, (tend hd.le).eventually hj] with G a1 a2 a3 a4
  refine a1 a3 z a4 (h3 ▸ hE) ?_
  rw [h4, nm_un, a2]; exact Or.inr rfl

theorem bnames {c0 c : C} (h0 : c0 < c) (hl : ∀ d < c, ∃ e < c, d < e) {ι : Type} [Countable ι]
    {φ : ι → Set Cd → Prop} (hφ : ∀ n, Dec (S.Le c) (φ n)) :
    ∃ (t : ι → ℕ → Cd) (dd : ι → ℕ → C), (∀ n k, dd n k < c ∧ S.Bd (dd n k) (t n k)) ∧
      ∀ᶠ G in ae (S.Le c), ∀ n, φ n G ↔ ∃ k, t n k ∈ G := by
  obtain ⟨s, hs⟩ := name (ppo (S := S) c) hφ S.bad fun h => S.bad_ok (le_self.1 h).1
  have ht : ∀ n k, ∃ p' d, d < c ∧ S.Bd d p' ∧ ∀ G, Fl (S.Le c) G → (s n k ∈ G ↔ p' ∈ G) := by
    intro n k
    by_cases hv : S.Vl c (s n k)
    · obtain ⟨p', d, h1, h2, h3, h4, h5⟩ := trunc h0 hl hv
      exact ⟨p', d, h2, h3, fun G hG => ⟨fun h => hG.up _ h _ h5, fun h => hG.up _ h _ h4⟩⟩
    · exact ⟨S.bad, c0, h0, fun e _ => S.badt e, fun G hG =>
        ⟨fun h => absurd (le_self.1 (hG.val _ h)) hv,
          fun h => absurd (le_self.1 (hG.val _ h)).1 S.bad_ok⟩⟩
  choose t dd h1 h2 h3 using ht
  refine ⟨t, dd, fun n k => ⟨h1 n k, h2 n k⟩, ?_⟩
  filter_upwards [hs, ae_fl] with G h4 h5 n
  rw [h4 n]; exact exists_congr fun k => h3 n k G h5

/-- Cohen reals: every infinite set is inside only countably many of them. -/
theorem hbase {Θ : Type} [LinearOrder Θ] (hΘ : ∀ i : Θ, (Iio i).Countable) [NoMaxOrder Θ] [Nonempty Θ]
    {coh : Θ → C} (hcoh : StrictMono coh) {c0 : C} (h1 : ∀ i, coh i < c0)
    (h2 : ∀ d < c0, ∃ i, d ≤ coh i) (hsp : ∀ i e G, S.Sp (coh i) e G = {J | J.Finite})
    {ι : ℕ → Z} (hι : Function.Injective ι) :
    HH S (fun i G => {n | ι n ∈ S.gs (coh i) G}) c0 := by
  intro P hP
  obtain ⟨i1⟩ := ‹Nonempty Θ›
  obtain ⟨t, dd, ht, hs⟩ := bnames (h1 i1) (fun d hd => by
    obtain ⟨i, hi⟩ := h2 d hd
    obtain ⟨j, hj⟩ := exists_gt i
    exact ⟨coh j, h1 j, hi.trans_lt (hcoh hj)⟩) hP
  choose f hf using fun n k => h2 _ (ht n k).1
  refine (countable_iUnion fun n => countable_iUnion fun k => hΘ (f n k)).mono ?_
  rintro i ⟨r, a1, a2, m, a3⟩
  by_contra hcon
  simp only [mem_iUnion, mem_Iio, not_exists, not_lt] at hcon
  set d := coh i
  have hd : d < c0 := h1 i
  have hP' : ∀ᶠ G in ae (S.Le c0), ∀ n, n ∈ P G ↔ n ∈ nm t (S.up d G) := by
    filter_upwards [hs, ae_fl] with G b1 b2 n
    rw [b1 n]
    exact exists_congr fun k => (bd_mem hd.le (fun e he => (ht n k).2 e
      (((hf n k).trans (hcoh.monotone (hcon n k))).trans he)) b2).symm
  obtain ⟨N, hN⟩ : ∃ N, ∀ n, N ≤ n → ι n ∉ S.E r d := by
    have hfin : {n | ι n ∈ S.E r d}.Finite := (S.E r d).finite_toSet.preimage hι.injOn
    obtain ⟨N, hN⟩ := hfin.bddAbove
    exact ⟨N + 1, fun n hn h => absurd (hN h) (by omega)⟩
  have hdec : ∀ n, Dec (S.Le d) fun G => max N m ≤ n ∧ n ∈ nm t G := fun n =>
    (Dec.cst _).and (ppo d) (Dec.ex fun k => Dec.mem (t n k))
  have a4 : frc (S.Le d) r fun G => ∃ n, max N m ≤ n ∧ n ∈ nm t G := by
    refine frc_dn hd.le a1 (Dec.ex hdec) ?_
    filter_upwards [a2, hP'] with G b1 b2 b3
    obtain ⟨n, hn, h⟩ := b1 b3 (max N m)
    exact ⟨n, hn, (b2 n).1 h⟩
  obtain ⟨q, n, a5, a6⟩ := ex_of_frc (ppo d) (le_self.2 (a1.mono hd.le)) hdec a4
  have hn : max N m ≤ n := by
    obtain ⟨G, _, g2, g3⟩ := rs (po d) a6 ((po d).l a5)
    exact (g3 g2).1
  obtain ⟨u, b1, b2, b3⟩ := neg1 hd (z := ι n) (fun e G => by rw [hsp]; exact finite_singleton _) a1 a5
    (hN n ((le_max_left _ _).trans hn))
  obtain ⟨G, g1, g2, ⟨⟨g3, g4⟩, g5⟩, g6⟩ := rs (po c0) (((a3.mono b1).and
    (frc_up hd.le (a6.mono b2))).and b3 |>.and hP') ((po c0).l b1)
  exact g5 g2 (g3 g2 n ((g6 n).2 (g4 g2).2) ((le_max_right _ _).trans hn))

end Sys
end QB
namespace QB
open Filter Set

theorem Ob.big {α : Set ℕ} {t' t : St} (h : Ob α t' t) {N k : ℕ} (hN : t'.2.1 ≤ N) (hk : t'.2.2 ≤ k) :
    Ob α (t'.1, N, k) t := ⟨h.1.trans hN, h.2.1.trans hk, h.2.2⟩

section
variable {C Cd K Θ : Type} [LinearOrder C] [WellFoundedLT C]

/-- the graph region coded by the generic set at `d` -/
def aa (S : Sys C Cd ZZ (K × K)) (d : C) (G : Set Cd) : Set ℕ :=
  {w | ∀ m s t, (w.unpair.1, (m, s), t) ∈ S.gs d G → w.unpair.2 ≤ m}

def Jp (S : Sys C Cd ZZ (K × K)) (d : C) (G : Set Cd) : Set ZZ :=
  {z | Nat.pair z.1 z.2.1.1 ∈ aa S d G}

structure Tk [LinearOrder K] [LinearOrder Θ] (S : Sys C Cd ZZ (K × K)) where
  coh : Θ → C
  hec : K → C
  top : C
  coh_mono : StrictMono coh
  hec_mono : StrictMono hec
  coh_hec : ∀ i ζ, coh i < hec ζ
  hec_top : ∀ ζ, hec ζ < top
  lim : ∀ d < top, ∃ e < top, d < e
  spCoh : ∀ i e G, S.Sp (coh i) e G = {J | J.Finite}
  spHec : ∀ ζ e G, S.Sp (hec ζ) e G = Id ∅ ∅ ∅ (fun _ => False)
  spId : ∀ d, (∀ i, coh i < d) → ∀ e G, ∃ b α y Q, S.Sp d e G = Id b α y Q
  bnd : ∀ (ξ : K) (F : Θ × ℕ × ℕ × ℕ → C), (∀ i, F i < top) → ∃ d < top, (∀ i, F i ≤ d) ∧
    (∀ ζ, hec ζ < d) ∧ ∀ e G, S.Sp d e G = Id (aa S (hec ξ) G) (aa S (hec e.2) G) ∅ (fun _ => False)
  cod : ∀ (A : K → ℕ → Cd) (B : K → ℕ → St × K) (F : K × ℕ → C), (∀ i, F i < top) →
    ∃ d < top, (∀ i, F i ≤ d) ∧ (∀ ζ, hec ζ < d) ∧ ∀ e G, S.Sp d e G =
      Id ∅ (aa S (hec e.2) G) (aa S (hec e.1) G)
        (fun t => ∃ k, A e.1 k ∈ G ∧ Ob (aa S (hec (B e.1 k).2) G) t (B e.1 k).1)

variable [LinearOrder K] [LinearOrder Θ] {S : Sys C Cd ZZ (K × K)} (T : Tk (Θ := Θ) S)
open Sys

theorem dec_aa {c : C} (d : C) (w : ℕ) : Dec (S.Le c) fun G => w ∈ aa S d G :=
  Dec.all (ppo c) fun _ => Dec.all (ppo c) fun _ => Dec.all (ppo c) fun _ =>
    (dec_gs _).imp (ppo c) (Dec.cst _)

theorem pair_aa {d : C} {G : Set Cd} {n m : ℕ} : Nat.pair n m ∈ aa S d G ↔
    ∀ m' s t, (n, (m', s), t) ∈ S.gs d G → m ≤ m' := by simp only [aa, mem_setOf_eq, Nat.unpair_pair]

theorem aa_up {c d x : C} (hx : x < d) (hd : d ≤ c) {G : Set Cd} (hG : Fl (S.Le c) G) :
    aa S x (S.up d G) = aa S x G := by simp only [aa, gs_up hx hd hG]

namespace Tk
include T

theorem T0 {c : C} {ζ : K} (hc : T.hec ζ < c) : ∀ᶠ G in ae (S.Le c), ∀ n, ∃ m s t,
    (n, (m, s), t) ∈ S.gs (T.hec ζ) G := by
  refine eventually_countable_forall.2 fun n => ?_
  have := Gpos hc (ζ, ζ) (θ := fun (z : ZZ) _ => z.1 = n) (fun z => Dec.cst _)
    (Eventually.of_forall fun G J hJ => by
      rw [T.spHec] at hJ
      obtain ⟨t', m, -, h⟩ := hJ.2 n (∅, 0, 0) ⟨Up.empty, fun ⟨_, _, h⟩ => h⟩
      exact ⟨_, h, rfl⟩)
  filter_upwards [this] with G ⟨⟨n', ⟨m, s⟩, t⟩, h1, h2⟩
  exact ⟨m, s, t, by rw [← show n' = n from h2]; exact h1⟩

omit T in
theorem mem_Jp {d : C} {G : Set Cd} {n m : ℕ} {s : Finset ℕ} {t : St} :
    (n, (m, s), t) ∈ Jp S d G ↔ Nat.pair n m ∈ aa S d G := Iff.rfl

theorem Tspec {d : C} {ζ : K} (h1 : T.hec ζ < d) : ∀ᶠ G in ae (S.Le d),
    Jp S (T.hec ζ) G ∈ Id ∅ ∅ ∅ (fun _ => False) := by
  filter_upwards [T.T0 h1] with G h2
  refine ⟨fun n m s m' s' t t' h3 h4 _ _ => mem_Jp.2 (pair_aa.2 fun m0 s0 t0 h5 => ?_), fun n t _ => ?_⟩
  · exact h4.trans (pair_aa.1 (mem_Jp.1 h3) m0 s0 t0 h5)
  · obtain ⟨m, s, t0, h3⟩ := h2 n
    refine ⟨t, m + 1, Ob.rfl, fun h4 => ?_⟩
    have := pair_aa.1 (mem_Jp.1 h4) m s t0 h3
    omega

theorem Tfin {c : C} {ζ η : K} (h : ζ < η) (hc : T.hec η < c) : ∀ᶠ G in ae (S.Le c),
    (S.gs (T.hec η) G ∩ Jp S (T.hec ζ) G).Finite := by
  have h1 := T.hec_mono h
  have := Gfin hc (Jp S (T.hec ζ)) (fun z => dec_aa (T.hec ζ) (Nat.pair z.1 z.2.1.1))
    (fun e => by simp only [T.spHec]; exact T.Tspec h1)
  filter_upwards [this, ae_fl] with G h2 h3
  have h4 : Jp S (T.hec ζ) (S.up (T.hec η) G) = Jp S (T.hec ζ) G := by
    simp only [Jp, aa_up h1 hc.le h3]
  rwa [h4] at h2

/-- the tower is increasing modulo finite sets -/
theorem T1 {c : C} {ζ η : K} (h : ζ ≤ η) (hc : T.hec η < c) : ∀ᶠ G in ae (S.Le c),
    ∃ k, Up (aa S (T.hec ζ) G) (aa S (T.hec η) G) k := by
  rcases h.eq_or_lt with rfl | h
  · exact Eventually.of_forall fun G => ⟨0, Up.rfl⟩
  filter_upwards [T.Tfin h hc, T.T0 ((T.hec_mono h).trans hc)] with G h1 h2
  choose b s t hb using h2
  have hfin : (⋃ z ∈ S.gs (T.hec η) G ∩ Jp S (T.hec ζ) G,
      (fun l => Nat.pair z.1 l) '' Iic (b z.1)).Finite :=
    h1.biUnion fun z _ => (finite_Iic _).image _
  obtain ⟨k, hk⟩ := hfin.bddAbove
  refine ⟨k + 1, fun w hw => ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hw', hk'⟩ := hcon
  simp only [aa, mem_setOf_eq, not_forall, not_le] at hw'
  obtain ⟨m, s', t', h3, h4⟩ := hw'
  have h6 : Nat.pair w.unpair.1 m ∈ aa S (T.hec ζ) G :=
    pair_aa.2 fun m0 s0 t0 h5 => h4.le.trans (hw _ _ _ h5)
  have h7 : w ≤ k := hk (mem_iUnion₂.2 ⟨(w.unpair.1, (m, s'), t'), ⟨h3, h6⟩, w.unpair.2,
    hw _ _ _ (hb _), Nat.pair_unpair w⟩)
  omega

theorem T2 {c : C} {ζ η : K} (h : ζ < η) (hc : T.hec η < c) : ∀ᶠ G in ae (S.Le c),
    ∀ k, ∃ w, k ≤ w ∧ w ∈ aa S (T.hec η) G ∧ w ∉ aa S (T.hec ζ) G := by
  classical
  filter_upwards [T.Tfin h hc, T.T0 hc] with G h1 h2 k
  obtain ⟨N, hN⟩ := (h1.image fun z => z.1).bddAbove
  have h3 : ∃ m, ∃ s t, (max k (N + 1), (m, s), t) ∈ S.gs (T.hec η) G := h2 _
  obtain ⟨s, t, h4⟩ := Nat.find_spec h3
  refine ⟨Nat.pair (max k (N + 1)) (Nat.find h3), (le_max_left _ _).trans (Nat.left_le_pair _ _),
    pair_aa.2 fun m s t h5 => ?_, fun h5 => ?_⟩
  · exact Nat.find_min' h3 ⟨s, t, h5⟩
  · have h6 := hN (mem_image_of_mem _ (show _ ∈ S.gs (T.hec η) G ∩ _ from ⟨h4, h5⟩))
    have h7 : N + 1 ≤ max k (N + 1) := le_max_right _ _
    exact absurd h6 (by simp only [not_le]; omega)

/-- the tower at the top level -/
def a (ζ : K) (G : Set Cd) : Set ℕ := aa S (T.hec ζ) G

theorem dUp {c : C} (ζ η : K) (k : ℕ) : Dec (S.Le c) fun G => Up (T.a ζ G) (T.a η G) k :=
  Dec.all (ppo c) fun w => (dec_aa _ w).imp (ppo c) ((dec_aa _ w).or (Dec.cst _))
theorem dOb {c : C} (ζ : K) (t' t : St) : Dec (S.Le c) fun G => Ob (T.a ζ G) t' t :=
  (Dec.cst _).and (ppo c) ((Dec.cst _).and (ppo c) ((Dec.cst _).and (ppo c)
    (Dec.all (ppo c) fun w => (Dec.cst _).imp (ppo c) ((Dec.cst _).imp (ppo c)
      ((Dec.cst _).imp (ppo c) (((dec_aa _ _).not (ppo c)).and (ppo c) (Dec.cst _)))))))

/-- the last forcing step -/
def LR (q p : Cd × St × K) : Prop := S.Le T.top q.1 p.1 ∧ frc (S.Le T.top) q.1 fun G =>
  Ob (T.a p.2.2 G) q.2.1 p.2.1 ∧ Up (T.a p.2.2 G) (T.a q.2.2 G) q.2.1.2.2

theorem lr_self {p : Cd × St × K} : T.LR p p ↔ S.Vl T.top p.1 :=
  ⟨fun h => le_self.1 h.1, fun h => ⟨le_self.2 h, Eventually.of_forall fun _ _ => ⟨Ob.rfl, Up.rfl⟩⟩⟩
theorem lr_left {p q : Cd} {x : St × K} (h : S.Le T.top q p) : T.LR (q, x) (p, x) :=
  ⟨h, Eventually.of_forall fun _ _ => ⟨Ob.rfl, Up.rfl⟩⟩

theorem lpo : PO T.LR where
  l h := T.lr_self.2 (le_def.1 h.1).1
  r' h := T.lr_self.2 (le_def.1 h.1).2.1
  tr := by
    intro x y z h1 h2
    refine ⟨(po _).tr h1.1 h2.1, ?_⟩
    filter_upwards [h1.2, h2.2.mono h1.1] with G a1 a2 a3
    obtain ⟨b1, b2⟩ := a1 a3
    obtain ⟨c1, c2⟩ := a2 a3
    exact ⟨c1.trans b1 c2, c2.trans b2 b1.2.1⟩

theorem up_ext {p : Cd} (hp : S.Vl T.top p) {ζ η : K} (h : ζ ≤ η) :
    ∃ q k, S.Le T.top q p ∧ frc (S.Le T.top) q fun G => Up (T.a ζ G) (T.a η G) k :=
  ex_of_frc (ppo _) (le_self.2 hp) (fun k => T.dUp ζ η k)
    ((T.T1 h (T.hec_top η)).mono fun _ h _ => h)

theorem comb {p q u : Cd} {t t0 t1 : St} {ζ ζ0 : K} (h1 : S.Le T.top u p) (h2 : S.Le T.top u q)
    (h : frc (S.Le T.top) u fun G => Ob (T.a ζ G) t1 t ∧ Ob (T.a ζ0 G) t1 t0) :
    ∃ u' k ζ', S.Le T.top u' u ∧ t1.2.2 ≤ k ∧ T.LR (u', (t1.1, t1.2.1, k), ζ') (p, t, ζ) ∧
      T.LR (u', (t1.1, t1.2.1, k), ζ') (q, t0, ζ0) := by
  obtain ⟨u1, k1, a1, a2⟩ := T.up_ext (le_def.1 h1).1 (le_max_left ζ ζ0)
  obtain ⟨u2, k2, a3, a4⟩ := T.up_ext (le_def.1 a1).1 (le_max_right ζ ζ0)
  have h3 := (po T.top).tr a3 a1
  refine ⟨u2, max t1.2.2 (max k1 k2), max ζ ζ0, h3, le_max_left _ _,
    ⟨(po _).tr h3 h1, ?_⟩, ⟨(po _).tr h3 h2, ?_⟩⟩
  · filter_upwards [h.mono h3, a2.mono a3] with G b1 b2 b3
    exact ⟨(b1 b3).1.big le_rfl (le_max_left _ _),
      (b2 b3).mono ((le_max_left _ _).trans (le_max_right _ _))⟩
  · filter_upwards [h.mono h3, a4] with G b1 b2 b3
    exact ⟨(b1 b3).2.big le_rfl (le_max_left _ _),
      (b2 b3).mono ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem lppo : Po T.LR where
  toPO := T.lpo
  cc := by
    intro A h1 h2
    by_contra hA
    obtain ⟨⟨t, n⟩, hn⟩ := unc_fib hA fun p => (p.2.1, (S.su p.1).card)
    obtain ⟨p, hp, q, hq, hpq, h⟩ := pig (fun p : Cd × St × K => S.E p.1) n _ (fun p => S.su p.1) hn
      fun i hi => (congrArg Prod.snd hi.2).le
    obtain ⟨u, h3, h4, -⟩ := cmp_of (T.lr_self.1 (h1 p hp.1)) (T.lr_self.1 (h1 q hq.1)) h
    have e1 : p.2.1 = t := congrArg Prod.fst hp.2
    have e2 : q.2.1 = t := congrArg Prod.fst hq.2
    obtain ⟨u', k, ζ', -, -, h5, h6⟩ := T.comb (t := p.2.1) (t0 := q.2.1) (t1 := t) (ζ := p.2.2)
      (ζ0 := q.2.2) h3 h4 (Eventually.of_forall fun _ _ => by rw [e1, e2]; exact ⟨Ob.rfl, Ob.rfl⟩)
    exact h2 p hp.1 q hq.1 hpq ⟨_, h5, h6⟩

omit T in
def pr (G : Set (Cd × St × K)) : Set Cd := {p | ∃ r, (p, r) ∈ G}
omit T in
def eR (G : Set (Cd × St × K)) : Set (ℕ × ℕ) := {w | ∃ x ∈ G, w ∈ x.2.1.1}

theorem pr_fl {G : Set (Cd × St × K)} (hG : Fl T.LR G) : Fl (S.Le T.top) (pr G) := by
  refine ⟨fun p ⟨r, h⟩ => (hG.val _ h).1, fun p ⟨r, h⟩ q hq => ⟨r, hG.up _ h _ (T.lr_left hq)⟩, ?_⟩
  rintro p ⟨r, h⟩ q ⟨s, h'⟩
  obtain ⟨z, hz, h1, h2⟩ := hG.dir _ h _ h'
  exact ⟨z.1, ⟨z.2, hz⟩, h1.1, h2.1⟩

theorem tendR : Tendsto pr (ae T.LR) (ae (S.Le T.top)) := by
  rintro A ⟨D, h1, h2⟩
  refine ⟨fun n => {q | q.1 ∈ D n}, fun n p hp => ?_, fun G hG h => ?_⟩
  · obtain ⟨r, hr, h3⟩ := h1 n p.1 hp.1
    exact ⟨(r, p.2), hr, T.lr_left h3⟩
  · refine h2 _ (T.pr_fl hG) fun n => ?_
    obtain ⟨q, hq, h3⟩ := h n
    exact ⟨q.1, ⟨q.2, hq⟩, h3⟩

theorem frcR {p : Cd} {x : St × K} {φ : Set Cd → Prop} (h : frc (S.Le T.top) p φ) :
    frc T.LR (p, x) fun G => φ (pr G) := by
  filter_upwards [T.tendR.eventually h] with G h1 h2 using h1 ⟨x, h2⟩

theorem dec_pr {φ : Set Cd → Prop} (h : Dec (S.Le T.top) φ) : Dec T.LR fun G => φ (pr G) := by
  obtain ⟨A, hA⟩ := h
  refine ⟨{q | q.1 ∈ A}, ?_⟩
  filter_upwards [T.tendR.eventually hA] with G h1
  rw [h1]
  exact ⟨fun ⟨p, hp, r, h⟩ => ⟨(p, r), hp, h⟩, fun ⟨q, hq, h⟩ => ⟨q.1, hq, q.2, h⟩⟩

omit T in
theorem dec_eR {r : Cd × St × K → Cd × St × K → Prop} (w : ℕ × ℕ) : Dec r fun G => w ∈ eR G :=
  (Dec.op {x : Cd × St × K | w ∈ x.2.1.1}).congr
    (Eventually.of_forall fun G => by simp [eR, and_comm])

theorem dObs (ζ : K) (t : St) : Dec T.LR fun G => Obs (T.a ζ (pr G)) (eR G) t :=
  (Dec.all T.lppo fun w => (Dec.cst (w ∈ (t.1 : Set (ℕ × ℕ)))).imp T.lppo (dec_eR w)).and T.lppo
    (Dec.all T.lppo fun w => (dec_eR w).imp T.lppo ((Dec.cst _).imp T.lppo ((Dec.cst _).imp T.lppo
      (((T.dec_pr (dec_aa _ w.2)).not T.lppo).and T.lppo (Dec.cst _)))))

/-- a condition in the generic filter speaks the truth -/
theorem OB (x : Cd × St × K) : ∀ᶠ G in ae T.LR, x ∈ G → Obs (T.a x.2.2 (pr G)) (eR G) x.2.1 := by
  have h : ∀ w : ℕ × ℕ, ∀ᶠ G in ae T.LR, (∃ q ∈ {q | frc T.LR q fun G => w ∉ x.2.1.1 →
      w.1 < x.2.1.2.1 → w.2 ∉ T.a x.2.2 (pr G) ∧ x.2.1.2.2 ≤ w.2}, q ∈ G) → w ∉ x.2.1.1 →
      w.1 < x.2.1.2.1 → w.2 ∉ T.a x.2.2 (pr G) ∧ x.2.1.2.2 ≤ w.2 := fun w => ae_frc T.lppo
  filter_upwards [eventually_countable_forall.2 h, ae_fl] with G h1 h2 h3
  refine ⟨fun w hw => ⟨x, h3, hw⟩, fun w ⟨y, hy, hw⟩ => h1 w ?_⟩
  obtain ⟨z, hz, h4, h5⟩ := h2.dir _ h3 _ hy
  have h6 : w ∈ z.2.1.1 := by
    obtain ⟨G', _, g2, g3⟩ := rs (po T.top) h5.2 ((po _).l h5.1)
    exact (g3 g2).1.2.2.1 hw
  refine ⟨z, ?_, hz⟩
  exact (T.frcR (x := z.2) h4.2).mono' fun G' h7 => h7.1.2.2.2 w h6

/-- membership of a condition in the generic filter is a closed condition on the generic set -/
theorem TR (x0 : Cd × St × K) : ∀ᶠ G in ae T.LR, x0.1 ∈ pr G →
    Obs (T.a x0.2.2 (pr G)) (eR G) x0.2.1 → x0 ∈ G := by
  obtain ⟨p0, t0, ζ0⟩ := x0
  refine ae_dn T.lppo ?_
  rintro ⟨p', t', ζ'⟩ hy
  by_cases hc : Cmp (S.Le T.top) p' p0
  swap
  · refine ⟨_, hy, ?_⟩
    filter_upwards [ae_fl] with G h1 h2 h3
    exact absurd ((T.pr_fl h1).cmp ⟨_, h2⟩ h3) hc
  obtain ⟨u, hu1, hu2⟩ := hc
  have hd : Dec (S.Le T.top) fun G => Obs (T.a ζ0 G) t'.1 t0 :=
    (Dec.cst _).and (ppo _) (Dec.all (ppo _) fun w => (Dec.cst _).imp (ppo _) ((Dec.cst _).imp (ppo _)
      ((Dec.cst _).imp (ppo _) (((dec_aa _ _).not (ppo _)).and (ppo _) (Dec.cst _)))))
  by_cases h : frc (S.Le T.top) u fun G => Obs (T.a ζ0 G) t'.1 t0
  · obtain ⟨u', k, ζ1, -, -, h1, h2⟩ := T.comb (t := t') (t0 := t0) (ζ := ζ') (ζ0 := ζ0)
      (t1 := (t'.1, max t'.2.1 t0.2.1, max t'.2.2 t0.2.2)) hu1 hu2 (h.mono' fun G h1 =>
      ⟨Ob.rfl.big (le_max_left _ _) (le_max_left _ _), le_max_right _ _, le_max_right _ _, h1⟩)
    refine ⟨_, h1, ?_⟩
    filter_upwards [ae_fl] with G h3 h4 _ _ using h3.up _ h4 _ h2
  · obtain ⟨u', h1, h2⟩ := not_frc (ppo _) hd ((po _).l hu1) h
    let M := t0.1.sup (fun w => w.1 + 1)
    let L := t0.1.sup (fun w => w.2 + 1)
    have hM : ∀ w ∈ t0.1, w.1 < M := fun w hw => Finset.le_sup (f := fun w : ℕ × ℕ => w.1 + 1) hw
    have hL : ∀ w ∈ t0.1, w.2 < L := fun w hw => Finset.le_sup (f := fun w : ℕ × ℕ => w.2 + 1) hw
    refine ⟨(u', (t'.1, max t'.2.1 M, max t'.2.2 L), ζ'), ⟨(po _).tr h1 hu1,
      Eventually.of_forall fun _ _ => ⟨Ob.rfl.big (le_max_left _ _) (le_max_left _ _), Up.rfl⟩⟩, ?_⟩
    filter_upwards [T.OB (u', (t'.1, max t'.2.1 M, max t'.2.2 L), ζ'),
      T.frcR (x := ((t'.1, max t'.2.1 M, max t'.2.2 L), ζ')) h2] with G h3 h4 h5 _ h6
    have h7 := h3 h5
    refine absurd ⟨fun w hw => ?_, fun w hw => h6.2 w (h7.1 hw)⟩ (h4 h5)
    by_contra h8
    exact absurd ((hL w hw).trans_le (le_max_right _ _))
      (not_lt.2 (h7.2 w (h6.1 hw) h8 ((hM w hw).trans_le (le_max_right _ _))).2)

/-- the preservation property for the last step -/
theorem hfin (hK : ∀ f : Θ → K, ∃ ζ, ∀ i, f i ≤ ζ) {A : Θ → Set Cd → Set ℕ}
    (hA : ∀ i n, Dec (S.Le T.top) fun G => n ∈ A i G) (hH : HH S A T.top)
    (P : Set (Cd × St × K) → Set ℕ) (hP : ∀ n, Dec T.LR fun G => n ∈ P G) :
    {i | ∃ x, T.LR x x ∧ frc T.LR x (fun G => ∀ N, ∃ n, N ≤ n ∧ n ∈ P G) ∧
      ∃ m, frc T.LR x fun G => ∀ n, n ∈ P G → m ≤ n → n ∈ A i (pr G)}.Countable := by
  by_contra hI
  set I := {i | ∃ x, T.LR x x ∧ frc T.LR x (fun G => ∀ N, ∃ n, N ≤ n ∧ n ∈ P G) ∧
      ∃ m, frc T.LR x fun G => ∀ n, n ∈ P G → m ≤ n → n ∈ A i (pr G)}
  obtain ⟨i00, hi00⟩ : I.Nonempty := by
    by_contra h; exact hI (by rw [not_nonempty_iff_eq_empty.1 h]; exact countable_empty)
  haveI : Nonempty (Cd × St × K) := ⟨hi00.choose⟩
  haveI : Nonempty Cd := ⟨hi00.choose.1⟩
  choose! x hx1 hx2 m hx3 using fun i (hi : i ∈ I) => hi
  obtain ⟨ζ, hζ⟩ := hK fun i => (x i).2.2
  choose! p k hp1 hp2 using fun i (hi : i ∈ I) => T.up_ext (T.lr_self.1 (hx1 i hi)) (hζ i)
  obtain ⟨⟨t, k1, m1⟩, hI'⟩ := unc_fib hI fun i => ((x i).2.1, k i, m i)
  let r : St × K := ((t.1, t.2.1, max t.2.2 k1), ζ)
  let Tn : ℕ → Set Cd := fun n => {q | ∃ z, S.Le T.top q z.1 ∧ T.LR z (z.1, r) ∧
    frc T.LR z (fun G => n ∈ P G) ∧ m1 ≤ n}
  have hdec : ∀ n, Dec (S.Le T.top) fun G => n ∈ {n | ∃ q ∈ Tn n, q ∈ G} := fun n => Dec.op _
  refine hI' ((hH (fun G => {n | ∃ q ∈ Tn n, q ∈ G}) hdec).mono ?_)
  rintro i ⟨hi, hi'⟩
  simp only [Prod.mk.injEq] at hi'
  obtain ⟨e1, e2, e3⟩ := hi'
  have hy : T.LR (p i, r) (x i) := by
    refine ⟨hp1 i hi, ?_⟩
    filter_upwards [hp2 i hi] with G h1 h2
    rw [e2] at h1; rw [e1]
    exact ⟨Ob.rfl.big le_rfl (le_max_left _ _), (h1 h2).mono (le_max_right _ _)⟩
  have hv : S.Vl T.top (p i) := (le_def.1 (hp1 i hi)).1
  refine ⟨p i, hv, frc_all fun N => ?_, 0, frc_all fun n => ?_⟩
  · by_contra hcon
    obtain ⟨v, h1, h2⟩ := not_frc (ppo _) (Dec.ex fun n => (Dec.cst (N ≤ n)).and (ppo _) (hdec n))
      (le_self.2 hv) hcon
    have h3 : T.LR (v, r) (x i) := T.lpo.tr (T.lr_left h1) hy
    obtain ⟨z, n, h6, h7⟩ := ex_of_frc T.lppo (T.lpo.l h3)
      (fun n => (Dec.cst (max N m1 ≤ n)).and T.lppo (hP n)) ((hx2 i hi).mono h3 |>.mono' fun G h => h _)
    have hn : max N m1 ≤ n := by
      obtain ⟨G, _, g2, g3⟩ := rs T.lpo h7 (T.lpo.l h6)
      exact (g3 g2).1
    have hz : S.Le T.top z.1 z.1 := (po _).l h6.1
    obtain ⟨G, g1, g2, g3⟩ := rs (po T.top) (h2.mono h6.1) hz
    exact g3 g2 ⟨n, (le_max_left _ _).trans hn, z.1, ⟨z, hz, ⟨hz, h6.2⟩,
      h7.mono' fun _ h => h.2, (le_max_right _ _).trans hn⟩, g2⟩
  · by_contra hcon
    obtain ⟨v, h1, h2⟩ := not_frc (ppo _) ((hdec n).imp (ppo _) ((Dec.cst (0 ≤ n)).imp (ppo _)
      (hA i n))) (le_self.2 hv) hcon
    have h3 : frc (S.Le T.top) v fun G => ∃ q ∈ Tn n, q ∈ G := h2.mono' fun G h => by
      by_contra h'; exact h fun h'' => absurd h'' h'
    obtain ⟨q, ⟨z, hz1, hz2, hz3, hz4⟩, v', h4, h5⟩ := cmp_of_frc (ppo _) ((po _).l h1) h3
    have h6 : T.LR (v', z.2) z := T.lr_left ((po _).tr h5 hz1)
    have h7 : T.LR (v', z.2) (x i) := by
      refine T.lpo.tr (b := (p i, r)) ⟨(po _).tr h4 h1, ?_⟩ hy
      exact hz2.2.mono ((po _).tr h5 hz1)
    obtain ⟨G, g1, g2, ⟨g3, g4⟩, g5⟩ := rs T.lpo (((hx3 i hi).mono h7).and (hz3.mono h6) |>.and
      (T.frcR (x := z.2) (h2.mono h4))) (T.lpo.l h6)
    exact g5 g2 fun _ _ => g3 g2 n (g4 g2) (by rw [e3]; exact hz4)

end Tk
end
end QB
namespace QB
open Filter Set
section
variable {C Cd K Θ : Type} [LinearOrder C] [WellFoundedLT C]
variable [LinearOrder K] [LinearOrder Θ] {S : Sys C Cd ZZ (K × K)} (T : Tk (Θ := Θ) S)
open Sys

theorem ini_eq {y : Set ℕ} {m : ℕ} {σ : ℕ × Finset ℕ} :
    ini y m = σ ↔ m = σ.1 ∧ ∀ w, w ∈ σ.2 ↔ (w < m ∧ w ∈ y) := by
  classical
  constructor
  · rintro rfl; refine ⟨rfl, fun w => ?_⟩; simp [ini]
  · rintro ⟨rfl, h⟩
    refine Prod.ext rfl (Finset.ext fun w => ?_)
    rw [h]; simp [ini]
theorem ini_inj {y y' : Set ℕ} (h : ∀ m, ini y m = ini y' m) : y = y' := by
  ext w
  have h1 := (ini_eq.1 (h (w + 1))).2 w
  have h2 := (ini_eq.1 (rfl : ini y' (w + 1) = ini y' (w + 1))).2 w
  rw [h2] at h1; simpa using h1.symm

namespace Tk
include T

theorem dec_ini {c : C} (ξ : K) (m : ℕ) (σ : ℕ × Finset ℕ) :
    Dec (S.Le c) fun G => ini (T.a ξ G) m = σ := by
  simp only [ini_eq]
  exact (Dec.cst _).and (ppo c) (Dec.all (ppo c) fun w =>
    (Dec.cst _).iff (ppo c) ((Dec.cst _).and (ppo c) (dec_aa _ _)))

theorem a_up {d : C} {ζ : K} (hd : T.hec ζ < d) (hdt : d ≤ T.top) {G : Set Cd}
    (hG : Fl (S.Le T.top) G) : T.a ζ (S.up d G) = T.a ζ G := aa_up hd hdt hG

theorem pnames {ι : Type} (φ : ι → Set (Cd × St × K) → Prop) (h : ∀ i, Dec T.LR (φ i)) [Nonempty K] :
    ∃ (s : ι → ℕ → Cd × St × K) (dd : ι × ℕ → C), (∀ i, dd i < T.top) ∧
      (∀ i k, S.Bd (dd (i, k)) (s i k).1) ∧ ∀ i, ∀ᶠ G in ae T.LR, φ i G ↔ ∃ k, s i k ∈ G := by
  obtain ⟨ζ0⟩ := ‹Nonempty K›
  have h1 : ∀ i, ∃ s : ℕ → Cd × St × K, ∀ᶠ G in ae T.LR, φ i G ↔ ∃ k, s k ∈ G := by
    intro i
    obtain ⟨s, hs⟩ := name T.lppo (fun _ : Unit => h i) (S.bad, (∅, 0, 0), ζ0)
      (fun h => S.bad_ok (T.lr_self.1 h).1)
    exact ⟨s (), hs.mono fun G h => h ()⟩
  choose s hs using h1
  have ht : ∀ i k, ∃ (p' : Cd × St × K) (d : C), d < T.top ∧ S.Bd d p'.1 ∧
      ∀ G, Fl T.LR G → (s i k ∈ G ↔ p' ∈ G) := by
    intro n k
    by_cases hv : S.Vl T.top (s n k).1
    · obtain ⟨p', d, h1, h2, h3, h4, h5⟩ := trunc (T.hec_top ζ0) T.lim hv
      exact ⟨(p', (s n k).2), d, h2, h3, fun G hG => ⟨fun h => hG.up _ h _ (T.lr_left h5),
        fun h => hG.up _ h _ (T.lr_left h4)⟩⟩
    · exact ⟨(S.bad, (∅, 0, 0), ζ0), T.hec ζ0, T.hec_top ζ0, fun e _ => S.badt e, fun G hG =>
        ⟨fun h => absurd (T.lr_self.1 (hG.val _ h)) hv,
          fun h => absurd (T.lr_self.1 (hG.val _ h)).1 S.bad_ok⟩⟩
  choose t dd h2 h3 h4 using ht
  refine ⟨t, fun x => dd x.1 x.2, fun x => h2 _ _, h3, fun i => ?_⟩
  filter_upwards [hs i, ae_fl] with G h5 h6
  rw [h5]; exact exists_congr fun k => h4 i k G h6

omit T in
theorem lift1 {c d : C} (hd : d ≤ c) {p : Cd} (hp : S.Vl d p) : ∃ q, S.Vl c q ∧ S.Le d q p := by
  obtain ⟨o, ho, hE, hJ⟩ := S.mkc ∅ (fun _ => ∅) (fun _ _ _ => S.bad) (fun _ _ => ⟨rfl, rfl⟩)
  have h1 : ∀ e, S.Vl e o := fun e => ⟨ho, fun x _ y => by
    rw [hJ]; filter_upwards [ae_fl] with G hG _
    rw [nm_bad hG]; exact S.Sp0 _ _ _⟩
  have h2 : S.Le d p o := le_def.2 ⟨hp, h1 d, fun e _ => ⟨by simp [hE], by
    rw [hJ]; filter_upwards [ae_fl] with G hG _
    rw [nm_bad hG]; simp⟩⟩
  obtain ⟨q, h3, h4⟩ := am hd (h1 c) h2
  exact ⟨q, (le_def.1 h3).1, h4⟩

/-- put a new element into the generic set at `d`, extending the stem of the last step -/
theorem add {d : C} (hd : ∀ ζ, T.hec ζ < d) (hdt : d < T.top) {p : Cd} {t : St} {ζ : K} {n : ℕ}
    (hp : S.Vl T.top p) {ψ : St × (ℕ × Finset ℕ) → Set Cd → Prop} (hψ : ∀ w, Dec (S.Le d) (ψ w))
    (h : frc (S.Le d) p fun G => ∃ w : St × (ℕ × Finset ℕ),
      (Ob (T.a ζ G) w.1 t ∧ (n, w.2, w.1) ∉ nm (S.J p d) G) ∧ ψ w G) :
    ∃ (u : Cd) (w : St × (ℕ × Finset ℕ)), T.LR (u, w.1, ζ) (p, t, ζ) ∧ (n, w.2, w.1) ∈ S.E u d ∧
      frc (S.Le d) u (ψ w) := by
  classical
  obtain ⟨q, w, h1, h2⟩ := ex_of_frc (ppo d) (le_self.2 (hp.mono hdt.le)) (fun w =>
    ((T.dOb ζ w.1 t).and (ppo d) ((dec_nm (S.J p d) (n, w.2, w.1)).not (ppo d))).and (ppo d) (hψ w)) h
  obtain ⟨u, h3, h4, h5, -⟩ := ext1 hdt hp h1 (insert (n, w.2, w.1) (S.E p d)) (S.J p d)
    (Finset.subset_insert _ _) (h2.mono' fun G a => ⟨Subset.rfl, fun z' b1 b2 => by
      rcases Finset.mem_insert.1 b1 with rfl | b1
      · exact a.1.2
      · exact absurd b1 b2⟩) fun e => (hp.2 d hdt e).mono h1
  refine ⟨u, w, ⟨h3, ?_⟩, h5 ▸ Finset.mem_insert_self _ _, (h2.mono h4).mono' fun G h => h.2⟩
  filter_upwards [frc_up hdt.le (h2.mono h4), ae_fl] with G h6 h7 h8
  have h9 := (h6 h8).1.1
  rw [T.a_up (hd ζ) hdt.le h7] at h9
  exact ⟨h9, Up.rfl⟩

theorem bound [Nonempty K] (hK : ∀ F : (Θ × ℕ × ℕ) × ℕ → K, ∃ ξ, ∀ i, F i ≤ ξ)
    (f : Θ → ℕ → ℕ → Set (Cd × St × K) → Prop) (hf : ∀ θ n m, Dec T.LR (f θ n m))
    (tot : ∀ θ n, ∀ᶠ G in ae T.LR, ∃ m, f θ n m G)
    (unq : ∀ θ n, ∀ᶠ G in ae T.LR, ∀ m m', f θ n m G → f θ n m' G → m = m') :
    ∃ g : ℕ → ℕ → Set (Cd × St × K) → Prop, (∀ n m, Dec T.LR (g n m)) ∧
      (∀ᶠ G in ae T.LR, ∀ n, ∃ m, g n m G) ∧ (∀ n m m' G, g n m G → g n m' G → m = m') ∧
      ∀ θ, ∀ᶠ G in ae T.LR, ∃ N, ∀ n, N ≤ n → ∀ m v, f θ n m G → g n v G → m ≤ v := by
  classical
  obtain ⟨s, dd, h1, h2, h3⟩ := T.pnames (fun x : Θ × ℕ × ℕ => f x.1 x.2.1 x.2.2) fun x => hf _ _ _
  obtain ⟨ξ, hξ⟩ := hK fun i => (s i.1 i.2).2.2
  obtain ⟨d, hdt, hF, hd, hSp⟩ := T.bnd ξ (fun i => dd ((i.1, i.2.1, i.2.2.1), i.2.2.2)) fun i => h1 _
  let Dt : Θ → Set Cd → Set ZZ := fun θ G => {z | ∃ m0 k, m0 ≤ z.2.1.1 ∧ (s (θ, z.1, m0) k).1 ∈ G ∧
    Ob (T.a (s (θ, z.1, m0) k).2.2 G) z.2.2 (s (θ, z.1, m0) k).2.1 ∧
    Up (T.a (s (θ, z.1, m0) k).2.2 G) (T.a ξ G) z.2.2.2.2}
  have hDt : ∀ θ z, Dec (S.Le d) fun G => z ∈ Dt θ G := fun θ z =>
    Dec.ex fun m0 => Dec.ex fun k => (Dec.cst _).and (ppo d) ((Dec.mem _).and (ppo d)
      ((T.dOb _ _ _).and (ppo d) (T.dUp _ _ _)))
  have hsp : ∀ θ e, ∀ᶠ G in ae (S.Le d), (Dt θ G)ᶜ ∈ S.Sp d e G := by
    rintro θ ⟨e1, ζ⟩
    have hden : ∀ n t, ∀ᶠ G in ae (S.Le d), ∃ x : St × ℕ, Ob (T.a ζ G) x.1 t ∧
        (n, ini ∅ x.2, x.1) ∈ Dt θ G := by
      intro n t
      refine ae_dn (ppo d) fun p hp => ?_
      obtain ⟨p1, a1, a2⟩ := lift1 hdt.le (le_self.1 hp)
      have h4 : ∀ᶠ G in ae T.LR, ∃ m0 k, s (θ, n, m0) k ∈ G := by
        filter_upwards [tot θ n, eventually_countable_forall.2 fun m => h3 (θ, n, m)] with G b1 b2
        obtain ⟨m, hm⟩ := b1
        exact ⟨m, (b2 m).1 hm⟩
      obtain ⟨G0, g1, g2, m0, k, g3⟩ := rs T.lpo h4 (p := (p1, t, ζ)) (T.lr_self.2 a1)
      obtain ⟨⟨q, t1, ζ1⟩, -, b1, b2⟩ := g1.dir _ g2 _ g3
      obtain ⟨q', k', b3, b4⟩ := T.up_ext (le_def.1 b1.1).1 (hξ ((θ, n, m0), k))
      have b5 := (po T.top).tr b3 b1.1
      refine ⟨q', (po d).tr (b5.mono hdt.le) a2, ?_⟩
      have hDc : Dec (S.Le d) fun G => ∃ x : St × ℕ, Ob (T.a ζ G) x.1 t ∧
        (n, ini ∅ x.2, x.1) ∈ Dt θ G := Dec.ex fun x => (T.dOb _ _ _).and (ppo d) (hDt θ _)
      refine frc_dn hdt.le (le_def.1 b5).1 hDc ?_
      filter_upwards [b1.2.mono b3, b2.2.mono b3, b4, ae_fl] with G c1 c2 c3 c4 c5
      refine ⟨((t1.1, t1.2.1, max t1.2.2 k'), m0), ?_, m0, k, le_rfl, ?_, ?_, ?_⟩
      · rw [T.a_up (hd _) hdt.le c4]; exact (c1 c5).1.big le_rfl (le_max_left _ _)
      · exact mem_up hdt.le c4 (c4.up _ c5 _ ((po _).tr b3 b2.1))
      · rw [T.a_up (hd _) hdt.le c4]; exact (c2 c5).1.big le_rfl (le_max_left _ _)
      · rw [T.a_up (hd _) hdt.le c4, T.a_up (hd _) hdt.le c4]
        exact (c3 c5).mono (le_max_right _ _)
    filter_upwards [eventually_countable_forall.2 fun n => eventually_countable_forall.2 (hden n)]
      with G b1
    rw [hSp]
    refine ⟨fun n m σ m' σ' t t' c1 c2 _ c4 c5 => c1 ?_, fun n t _ => ?_⟩
    · obtain ⟨m0, k, e1, e2, e3, e4⟩ := c5
      exact ⟨m0, k, le_trans e1 c2, e2, e3.trans c4 e4, e4.mono c4.2.1⟩
    · obtain ⟨⟨t', m⟩, c1, c2⟩ := b1 n t
      exact ⟨t', m, c1, fun h => h c2⟩
  let Gg : ℕ → ℕ → Set (Cd × St × K) → Prop := fun n v G => ∃ x : Finset ℕ × St,
    (n, (v, x.1), x.2) ∈ S.gs d (pr G) ∧ Obs (T.a ξ (pr G)) (eR G) x.2
  have hGg : ∀ n v, Dec T.LR (Gg n v) := fun n v => Dec.ex fun x =>
    (T.dec_pr (dec_gs _)).and T.lppo (T.dObs _ _)
  have hex : ∀ n, ∀ᶠ G in ae T.LR, ∃ v, Gg n v G := by
    intro n
    refine ae_dn T.lppo ?_
    rintro ⟨p, t, ζ⟩ hp
    have hv := T.lr_self.1 hp
    obtain ⟨p1, k1, a1, a2⟩ := T.up_ext hv (le_max_left ζ ξ)
    obtain ⟨p2, k2, a3, a4⟩ := T.up_ext (le_def.1 a1).1 (le_max_right ζ ξ)
    have hv2 := (le_def.1 a3).1
    let t1 : St := (t.1, t.2.1, max t.2.2 (max k1 k2))
    have h5 : T.LR (p2, t1, max ζ ξ) (p, t, ζ) := by
      refine ⟨(po _).tr a3 a1, ?_⟩
      filter_upwards [a2.mono a3] with G b1 b2
      exact ⟨Ob.rfl.big le_rfl (le_max_left _ _),
        (b1 b2).mono ((le_max_left _ _).trans (le_max_right _ _))⟩
    have h6 : frc (S.Le d) p2 fun G => Up (T.a ξ G) (T.a (max ζ ξ) G) k2 := by
      refine frc_dn hdt.le hv2 (T.dUp _ _ _) ?_
      filter_upwards [a4, ae_fl] with G b1 b2 b3
      rw [T.a_up (hd _) hdt.le b2, T.a_up (hd _) hdt.le b2]; exact b1 b3
    obtain ⟨u, w, b1, b2, -⟩ := T.add hd hdt (n := n) (t := t1) (ζ := max ζ ξ) hv2
      (ψ := fun _ _ => True) (fun _ => Dec.cst _) (by
        filter_upwards [h6, hv2.2 d hdt (max ζ ξ, max ζ ξ)] with G c1 c2 c3
        have c4 := c2 c3
        rw [hSp] at c4
        obtain ⟨t', m, c5, c6⟩ := c4.2 n t1 ⟨(c1 c3).mono
          ((le_max_right _ _).trans (le_max_right _ _)), fun ⟨_, _, h⟩ => h⟩
        exact ⟨(t', ini ∅ m), ⟨c5, c6⟩, trivial⟩)
    refine ⟨_, T.lpo.tr b1 h5, ?_⟩
    filter_upwards [T.OB (u, w.1, max ζ ξ), T.frcR (x := (w.1, max ζ ξ)) (a4.mono b1.1),
      T.frcR (x := (w.1, max ζ ξ)) b1.2] with G c1 c2 c3 c4
    refine ⟨w.2.1, (w.2.2, w.1), ⟨u, ⟨_, c4⟩, b2⟩, (c1 c4).weak ((c2 c4).mono ?_)⟩
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (c3 c4).1.2.1
  refine ⟨fun n v G => Gg n v G ∧ ∀ v' < v, ¬ Gg n v' G, fun n v => (hGg n v).and T.lppo
    (Dec.all T.lppo fun v' => (Dec.cst _).imp T.lppo ((hGg n v').not T.lppo)), ?_, ?_, fun θ => ?_⟩
  · filter_upwards [eventually_countable_forall.2 hex] with G b1 n
    exact ⟨Nat.find (b1 n), Nat.find_spec (b1 n), fun v' hv' => Nat.find_min (b1 n) hv'⟩
  · rintro n m m' G ⟨b1, b2⟩ ⟨b3, b4⟩
    rcases lt_trichotomy m m' with h | h | h
    · exact absurd b1 (b4 m h)
    · exact h
    · exact absurd b3 (b2 m' h)
  · have h4 := T.tendR.eventually (Gfin hdt (fun G => (Dt θ G)ᶜ)
      (fun z => (hDt θ z).not (ppo d)) (hsp θ))
    filter_upwards [h4, ae_fl, eventually_countable_forall.2 (unq θ),
      eventually_countable_forall.2 fun x : ℕ × ℕ => h3 (θ, x.1, x.2),
      eventually_countable_forall.2 fun x : ℕ × ℕ × ℕ => T.TR (s (θ, x.1, x.2.1) x.2.2)]
      with G b1 b2 b3 b4 b5
    obtain ⟨N, hN⟩ := (b1.image fun z => z.1).bddAbove
    refine ⟨N + 1, fun n hn m v hm ⟨⟨x, c1, c2⟩, _⟩ => ?_⟩
    have b6 := T.pr_fl b2
    have h5 : (n, (v, x.1), x.2) ∈ Dt θ (S.up d (pr G)) := by
      by_contra hcon
      exact absurd (hN (mem_image_of_mem _ (show _ ∈ _ ∩ _ from ⟨c1, hcon⟩))) (by simp only [not_le]; omega)
    obtain ⟨m0, k, e1, e2, e3, e4⟩ := h5
    rw [T.a_up (hd _) hdt.le b6] at e3
    rw [T.a_up (hd _) hdt.le b6, T.a_up (hd _) hdt.le b6] at e4
    have e5 := b5 (n, m0, k) ((bd_mem hdt.le (fun e he => h2 (θ, n, m0) k e
      ((hF (θ, n, m0, k)).trans he)) b6).1 e2) (Obs.trans e3 c2 e4)
    have e6 := (b4 (n, m0)).2 ⟨k, e5⟩
    rw [b3 n m m0 hm e6]; exact e1

end Tk
end
end QB
namespace QB
open Filter Set
section
variable {C Cd K Θ : Type} [LinearOrder C] [WellFoundedLT C]
variable [LinearOrder K] [LinearOrder Θ] {S : Sys C Cd ZZ (K × K)} (T : Tk (Θ := Θ) S)
open Sys
namespace Tk
include T

theorem a_ne {c : C} {ξ η : K} (h : ξ ≠ η) (hc : ∀ ζ, T.hec ζ < c) :
    ∀ᶠ G in ae (S.Le c), T.a ξ G ≠ T.a η G := by
  rcases lt_or_gt_of_ne h with h | h
  · filter_upwards [T.T2 h (hc _)] with G h1 h2
    obtain ⟨w, -, h3, h4⟩ := h1 0
    have h2' : aa S (T.hec ξ) G = aa S (T.hec η) G := h2
    exact h4 (h2' ▸ h3)
  · filter_upwards [T.T2 h (hc _)] with G h1 h2
    obtain ⟨w, -, h3, h4⟩ := h1 0
    have h2' : aa S (T.hec ξ) G = aa S (T.hec η) G := h2
    exact h4 (h2' ▸ h3)

theorem coding [Nonempty K] (A : K → Set (Cd × St × K) → Prop) (hA : ∀ ξ, Dec T.LR (A ξ)) :
    ∃ U : ℕ → (ℕ × Finset ℕ) → Set (Cd × St × K) → Prop, (∀ n σ, Dec T.LR (U n σ)) ∧
      ∀ ξ, ∀ᶠ G in ae T.LR, A ξ G ↔ ∃ n, ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G := by
  classical
  obtain ⟨s, dd, h1, h2, h3⟩ := T.pnames A hA
  obtain ⟨d, hdt, hF, hd, hSp⟩ := T.cod (fun ξ k => (s ξ k).1)
    (fun ξ k => ((s ξ k).2.1, (s ξ k).2.2)) dd h1
  refine ⟨fun n σ G => ∃ t, (n, σ, t) ∈ S.gs d (pr G) ∧ Obs ∅ (eR G) t, fun n σ => Dec.ex fun t =>
    (T.dec_pr (dec_gs _)).and T.lppo ((Dec.all T.lppo fun w => (Dec.cst (w ∈ (t.1 : Set (ℕ × ℕ)))).imp
      T.lppo (dec_eR w)).and T.lppo (Dec.all T.lppo fun w => (dec_eR w).imp T.lppo ((Dec.cst _).imp
        T.lppo ((Dec.cst _).imp T.lppo (Dec.cst _))))), fun ξ => ?_⟩
  -- the coded points are not killed
  have key1 : ∀ k, ∀ᶠ G in ae T.LR, s ξ k ∈ G → ∃ n, ∀ m,
      ¬ ∃ t, (n, ini (T.a ξ (pr G)) m, t) ∈ S.gs d (pr G) ∧ Obs ∅ (eR G) t := by
    intro k
    let J : Set Cd → Set ZZ := fun G => {z | (s ξ k).1 ∈ G ∧ ini (T.a ξ G) z.2.1.1 = z.2.1 ∧
      ∃ t'', Ob ∅ t'' z.2.2 ∧ Ob (T.a (s ξ k).2.2 G) t'' (s ξ k).2.1}
    have hJ : ∀ z, Dec (S.Le d) fun G => z ∈ J G := fun z => (Dec.mem _).and (ppo d)
      ((T.dec_ini _ _ _).and (ppo d) (Dec.ex fun t'' => (Dec.cst _).and (ppo d) (T.dOb _ _ _)))
    have hsp : ∀ e, ∀ᶠ G in ae (S.Le d), J G ∈ S.Sp d e G := by
      rintro ⟨ξ', ζ'⟩
      have hne : ∀ᶠ G in ae (S.Le d), ξ' ≠ ξ → ∃ m, ini (T.a ξ' G) m ≠ ini (T.a ξ G) m := by
        by_cases h : ξ' = ξ
        · exact Eventually.of_forall fun _ h' => absurd h h'
        · filter_upwards [T.a_ne h hd] with G b1 _
          by_contra hcon
          push Not at hcon
          exact b1 (ini_inj hcon)
      filter_upwards [hne] with G b1
      rw [hSp]
      refine ⟨fun n m σ m' σ' t t' c1 c2 c3 c4 => ?_, fun n t ht => ?_⟩
      · obtain ⟨e1, e2, t'', e3, e4⟩ := c1
        refine ⟨e1, ?_, t'', c4.tr e3, e4⟩
        have e2' : ini (T.a ξ G) m' = (m', σ') := e2
        have e5 := ini_res (y := T.a ξ G) c2
        rw [e2'] at e5
        exact Prod.ext rfl (e5.trans c3.symm)
      · by_cases h : ξ' = ξ
        · subst h
          by_cases hp : (s ξ' k).1 ∈ G
          · obtain ⟨t', c1, c2⟩ := refute (t := t) (α := aa S (T.hec ζ') G)
              (β := T.a (s ξ' k).2.2 G) (t0 := (s ξ' k).2.1)
              fun ⟨t'', c1, c2⟩ => ht.2 ⟨t'', c1, k, hp, c2⟩
            exact ⟨t', 0, c1, fun c3 => c2 c3.2.2⟩
          · exact ⟨t, 0, Ob.rfl, fun c3 => hp c3.1⟩
        · obtain ⟨m, hm⟩ := b1 h
          exact ⟨t, m, Ob.rfl, fun c3 => hm c3.2.1.symm⟩
    filter_upwards [T.tendR.eventually (Gfin hdt J hJ hsp), ae_fl, T.OB (s ξ k)] with G b1 b2 b3 b4
    obtain ⟨N, hN⟩ := (b1.image fun z => z.1).bddAbove
    have b6 := T.pr_fl b2
    refine ⟨N + 1, fun m ⟨t, c1, c2⟩ => ?_⟩
    obtain ⟨t'', c3, c4⟩ := compat c2 (b3 b4)
    have h5 : (N + 1, ini (T.a ξ (pr G)) m, t) ∈ J (S.up d (pr G)) := by
      refine ⟨mem_up hdt.le b6 ⟨_, b4⟩, ?_, t'', c3, ?_⟩
      · rw [T.a_up (hd _) hdt.le b6]; rfl
      · rw [T.a_up (hd _) hdt.le b6]; exact c4
    exact absurd (hN (mem_image_of_mem _ (show _ ∈ _ ∩ _ from ⟨c1, h5⟩))) (by simp)
  -- all other points are killed at every level
  have key2 : ∀ n, ∀ᶠ G in ae T.LR, (∃ k, s ξ k ∈ G) ∨ ∃ m t,
      (n, ini (T.a ξ (pr G)) m, t) ∈ S.gs d (pr G) ∧ Obs ∅ (eR G) t := by
    intro n
    refine ae_dn T.lppo ?_
    rintro ⟨p, t, ζ⟩ hp
    by_cases hc : ∃ k, Cmp T.LR (p, t, ζ) (s ξ k)
    · obtain ⟨k, z, c1, c2⟩ := hc
      refine ⟨z, c1, ?_⟩
      filter_upwards [ae_fl] with G b1 b2 using Or.inl ⟨k, b1.up _ b2 _ c2⟩
    have hv := T.lr_self.1 hp
    let R : St × ℕ → Set Cd → Prop := fun x G => Ob (T.a ζ G) x.1 t ∧ (s ξ x.2).1 ∈ G ∧
      Ob (T.a (s ξ x.2).2.2 G) x.1 (s ξ x.2).2.1
    have hR : ∀ x, Dec (S.Le d) (R x) := fun x => (T.dOb _ _ _).and (ppo d)
      ((Dec.mem _).and (ppo d) (T.dOb _ _ _))
    have h4 : frc (S.Le d) p fun G => ¬ ∃ x, R x G := by
      by_contra hcon
      obtain ⟨q, a1, a2⟩ := not_frc (ppo d) ((Dec.ex hR).not (ppo d)) (le_self.2 (hv.mono hdt.le)) hcon
      obtain ⟨q', ⟨t'', k⟩, a3, a4⟩ := ex_of_frc (ppo d) ((po d).l a1) hR (a2.mono' fun G h => not_not.1 h)
      obtain ⟨_, rfl, q'', a5, a6⟩ := cmp_of_frc (S := {(s ξ k).1}) (ppo d) ((po d).l a3)
        (a4.mono' fun G h => ⟨_, rfl, h.2.1⟩)
      obtain ⟨w, a7, a8⟩ := am hdt.le hv ((po d).tr a5 ((po d).tr a3 a1))
      have a9 : S.Le T.top w (s ξ k).1 := bd_le (le_def.1 a7).1
        (fun e he => h2 ξ k e ((hF (ξ, k)).trans he)) ((po d).tr a8 a6)
      obtain ⟨u', k', ζ', -, -, c1, c2⟩ := T.comb (t := t) (t0 := (s ξ k).2.1) (t1 := t'')
        (ζ := ζ) (ζ0 := (s ξ k).2.2) a7 a9 (by
          filter_upwards [frc_up hdt.le (a4.mono ((po d).tr a8 a5)), ae_fl] with G b1 b2 b3
          have b4 := b1 b3
          simp only [R] at b4
          rw [T.a_up (hd _) hdt.le b2, T.a_up (hd _) hdt.le b2] at b4
          exact ⟨b4.1, b4.2.2⟩)
      exact hc ⟨k, _, c1, c2⟩
    obtain ⟨u, w, b1, b2, b3⟩ := T.add hd hdt (n := n) (t := t) (ζ := ζ) hv
      (ψ := fun w G => ∃ m, ini (T.a ξ G) m = w.2) (fun w => Dec.ex fun m => T.dec_ini _ _ _) (by
        filter_upwards [h4, hv.2 d hdt (ξ, ζ)] with G c1 c2 c3
        have c4 := c2 c3
        rw [hSp] at c4
        obtain ⟨t', m, c5, c6⟩ := c4.2 n t ⟨Up.empty, fun ⟨t'', e1, k, e2, e3⟩ =>
          c1 c3 ⟨(t'', k), e1, e2, e3⟩⟩
        exact ⟨(t', ini (T.a ξ G) m), ⟨c5, c6⟩, m, rfl⟩)
    refine ⟨_, b1, ?_⟩
    filter_upwards [T.OB (u, w.1, ζ), T.frcR (x := (w.1, ζ)) (frc_up hdt.le b3), ae_fl]
      with G c1 c2 c3 c4
    obtain ⟨m, hm⟩ := c2 c4
    rw [T.a_up (hd _) hdt.le (T.pr_fl c3)] at hm
    exact Or.inr ⟨m, w.1, ⟨u, ⟨_, c4⟩, by rw [hm]; exact b2⟩, (c1 c4).weak Up.empty⟩
  filter_upwards [h3 ξ, eventually_countable_forall.2 key1, eventually_countable_forall.2 key2]
    with G b1 b2 b3
  rw [b1]
  refine ⟨fun ⟨k, hk⟩ => b2 k hk, fun ⟨n, hn⟩ => ?_⟩
  rcases b3 n with h | ⟨m, t, h⟩
  · exact h
  · exact absurd ⟨t, h⟩ (hn m)

/-- the unbounded family: a bound for the `j`-th column of the last generic set inside `a ξ` -/
def Yb (ξ : K) (j k : ℕ) (G : Set (Cd × St × K)) : Prop :=
  ∀ w, (j, w) ∈ eR G → w ∈ T.a ξ (pr G) → w < k
def Y (ξ : K) (j k : ℕ) (G : Set (Cd × St × K)) : Prop := T.Yb ξ j k G ∧ ∀ k' < k, ¬ T.Yb ξ j k' G

theorem dYb (ξ : K) (j k : ℕ) : Dec T.LR (T.Yb ξ j k) := Dec.all T.lppo fun w =>
  (dec_eR _).imp T.lppo ((T.dec_pr (dec_aa _ _)).imp T.lppo (Dec.cst _))
theorem dY (ξ : K) (j k : ℕ) : Dec T.LR (T.Y ξ j k) := (T.dYb ξ j k).and T.lppo
  (Dec.all T.lppo fun k' => (Dec.cst _).imp T.lppo ((T.dYb ξ j k').not T.lppo))

/-- freeze a column -/
theorem freeze {p : Cd} {t : St} {ζ ξ η : K} (hp : S.Vl T.top p) (j : ℕ) :
    ∃ u k ζ', S.Le T.top u p ∧ T.LR (u, (t.1, max t.2.1 (j + 1), k), ζ') (p, t, ζ) ∧
      ∀ᶠ G in ae T.LR, (u, (t.1, max t.2.1 (j + 1), k), ζ') ∈ G → ∀ w, (j, w) ∈ eR G →
        (j, w) ∉ t.1 → w ∉ T.a ξ (pr G) ∧ w ∉ T.a η (pr G) := by
  obtain ⟨p1, k1, a1, a2⟩ := T.up_ext hp (le_max_left ζ (max ξ η))
  obtain ⟨p2, k2, a3, a4⟩ := T.up_ext (ζ := ξ) (η := max ζ (max ξ η)) (le_def.1 a1).1
    ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨p3, k3, a5, a6⟩ := T.up_ext (ζ := η) (η := max ζ (max ξ η)) (le_def.1 a3).1
    ((le_max_right _ _).trans (le_max_right _ _))
  have h1 := (po T.top).tr a5 a3
  have h2 := (po T.top).tr h1 a1
  refine ⟨p3, max (max t.2.2 k1) (max k2 k3), max ζ (max ξ η), h2, ⟨h2, ?_⟩, ?_⟩
  · filter_upwards [a2.mono h1] with G b1 b2
    exact ⟨Ob.rfl.big (le_max_left _ _) ((le_max_left _ _).trans (le_max_left _ _)),
      (b1 b2).mono ((le_max_right _ _).trans (le_max_left _ _))⟩
  · filter_upwards [T.OB (p3, (t.1, max t.2.1 (j + 1), max (max t.2.2 k1) (max k2 k3)), max ζ (max ξ η)),
      T.frcR (x := ((t.1, max t.2.1 (j + 1), max (max t.2.2 k1) (max k2 k3)), max ζ (max ξ η)))
        (a4.mono a5),
      T.frcR (x := ((t.1, max t.2.1 (j + 1), max (max t.2.2 k1) (max k2 k3)), max ζ (max ξ η))) a6]
      with G b1 b2 b2' b3 w b4 b5
    obtain ⟨b6, b7⟩ := (b1 b3).2 _ b4 b5 (lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _))
    have b7' : max (max t.2.2 k1) (max k2 k3) ≤ w := b7
    have hk2 : k2 ≤ w := ((le_max_left _ _).trans (le_max_right _ _)).trans b7'
    have hk3 : k3 ≤ w := ((le_max_right _ _).trans (le_max_right _ _)).trans b7'
    refine ⟨fun b8 => ?_, fun b8 => ?_⟩
    · exact (b2 b3 w b8).elim b6 (not_lt.2 hk2)
    · exact (b2' b3 w b8).elim b6 (not_lt.2 hk3)

theorem Ytot (ξ : K) : ∀ᶠ G in ae T.LR, ∀ j, ∃ k, T.Y ξ j k G := by
  have h : ∀ j, ∀ᶠ G in ae T.LR, ∃ k, T.Yb ξ j k G := by
    intro j
    refine ae_dn T.lppo ?_
    rintro ⟨p, t, ζ⟩ hp
    obtain ⟨u, k, ζ', -, h1, h2⟩ := T.freeze (t := t) (ζ := ζ) (ξ := ξ) (η := ξ) (T.lr_self.1 hp) j
    refine ⟨_, h1, ?_⟩
    filter_upwards [h2] with G b1 b2
    refine ⟨t.1.sup (fun w => w.2 + 1), fun w b3 b4 => ?_⟩
    by_cases b5 : (j, w) ∈ t.1
    · exact Finset.le_sup (f := fun w : ℕ × ℕ => w.2 + 1) b5
    · exact absurd b4 (b1 b2 w b3 b5).1
  classical
  filter_upwards [eventually_countable_forall.2 h] with G b1 j
  exact ⟨Nat.find (b1 j), Nat.find_spec (b1 j), fun k' hk' => Nat.find_min (b1 j) hk'⟩


/-- different members of the family are different functions -/
theorem Yne {ξ η : K} (h : ξ < η) : ∀ᶠ G in ae T.LR, ∃ j, ∀ k, T.Y ξ j k G → ¬ T.Y η j k G := by
  classical
  refine ae_dn T.lppo ?_
  rintro ⟨p, t, ζ⟩ hp
  have hv := T.lr_self.1 hp
  obtain ⟨q, w, a1, a2⟩ := ex_of_frc (φ := fun w G => w ∈ T.a η G ∧ w ∉ T.a ξ G) (ppo _)
    (le_self.2 hv) (fun w => (dec_aa _ w).and (ppo _) ((dec_aa _ w).not (ppo _)))
    ((T.T2 h (T.hec_top η)).mono fun G b1 _ => let ⟨w, _, h⟩ := b1 0; ⟨w, h⟩)
  let j := max t.2.1 (t.1.sup (fun w => w.1 + 1))
  have hj : ∀ w ∈ t.1, w.1 < j := fun w hw =>
    lt_of_lt_of_le (Finset.le_sup (f := fun w : ℕ × ℕ => w.1 + 1) hw) (le_max_right _ _)
  let t1 : St := (insert (j, w) t.1, t.2.1, t.2.2)
  have h1 : T.LR (q, t1, ζ) (p, t, ζ) := by
    refine ⟨a1, Eventually.of_forall fun G _ => ⟨⟨le_rfl, le_rfl, by simp [t1], fun x hx hx' hn => ?_⟩, Up.rfl⟩⟩
    have hx2 : x ∈ insert (j, w) t.1 := hx
    rcases Finset.mem_insert.1 hx2 with rfl | hx
    · exact absurd hn (not_lt.2 (le_max_left _ _))
    · exact absurd hx hx'
  obtain ⟨u, k, ζ', h0, h2, h3⟩ := T.freeze (t := t1) (ζ := ζ) (ξ := ξ) (η := η) (T.lr_self.1 (T.lpo.l h1)) j
  refine ⟨_, T.lpo.tr h2 h1, ?_⟩
  filter_upwards [h3, T.frcR (x := ((t1.1, max t1.2.1 (j + 1), k), ζ')) (a2.mono h0)] with G b1 b2 b3
  refine ⟨j, fun k0 c1 c2 => ?_⟩
  obtain ⟨b4, b5⟩ := b2 b3
  have c3 : w < k0 := c2.1 w ⟨_, b3, Finset.mem_insert_self _ _⟩ b4
  refine c1.2 0 (by omega) fun w' c4 c5 => ?_
  by_cases c6 : (j, w') ∈ t1.1
  · rcases Finset.mem_insert.1 c6 with c7 | c7
    · have c8 : w' = w := congrArg Prod.snd c7
      exact absurd (c8 ▸ c5) b5
    · exact absurd (hj _ c7) (lt_irrefl _)
  · exact absurd c5 (b1 b3 w' c4 c6).1

/-- no function dominates the family -/
theorem unb [NoMaxOrder K] [Nonempty K] (hK : ∀ F : ℕ → K, ∃ ξ, ∀ i, F i ≤ ξ)
    (g : ℕ → ℕ → Set (Cd × St × K) → Prop) (hg : ∀ n m, Dec T.LR (g n m))
    (tot : ∀ᶠ G in ae T.LR, ∀ n, ∃ m, g n m G) (p0 : Cd × St × K) (hp0 : T.LR p0 p0) :
    ∃ ξ, ¬ frc T.LR p0 fun G => ∃ k, ∀ n, k < n → ∀ v m, g n m G → T.Y ξ n v G → v ≤ m := by
  classical
  by_contra hcon
  push Not at hcon
  have h1 : ∀ ξ, ∃ q k, T.LR q p0 ∧ frc T.LR q fun G => ∀ n, k < n → ∀ v m, g n m G → T.Y ξ n v G → v ≤ m :=
    fun ξ => ex_of_frc T.lppo hp0 (fun k => Dec.all T.lppo fun n => (Dec.cst _).imp T.lppo
      (Dec.all T.lppo fun v => Dec.all T.lppo fun m => (hg n m).imp T.lppo
        ((T.dY ξ n v).imp T.lppo (Dec.cst _)))) (hcon ξ)
  choose q k hq1 hq2 using h1
  obtain ⟨n0, hn0⟩ : ∃ n0, ∀ ζ, ∃ ξ, ζ < ξ ∧ max (k ξ) (q ξ).2.1.2.1 = n0 := by
    by_contra h
    push Not at h
    choose F hF using h
    obtain ⟨ζ, hζ⟩ := hK F
    obtain ⟨ξ, hξ⟩ := exists_gt ζ
    exact hF _ ξ ((hζ _).trans_lt hξ) rfl
  let n := n0 + 1
  let D : Set (Cd × St × K) := {x | T.LR x x ∧ ∃ m, frc T.LR x (g n m)}
  obtain ⟨D0, d1, d2, d3⟩ := pre T.lppo D
  have h4 : ∀ᶠ G in ae T.LR, ∃ x ∈ D0, x ∈ G := by
    have : ∀ᶠ G in ae T.LR, ∃ x ∈ D, x ∈ G := by
      refine ae_dn T.lppo fun x hx => ?_
      obtain ⟨y, m, c1, c2⟩ := ex_of_frc T.lppo hx (hg n) (tot.mono fun G h _ => h n)
      exact ⟨y, c1, Eventually.of_forall fun G h => ⟨y, ⟨T.lpo.l c1, m, c2⟩, h⟩⟩
    filter_upwards [this, d3] with G b1 b2 using b2 b1
  have hne : D0.Nonempty := by
    obtain ⟨G, _, _, x, hx, _⟩ := rs T.lpo h4 hp0
    exact ⟨x, hx⟩
  obtain ⟨e, he⟩ := d2.exists_eq_range hne
  obtain ⟨ζ, hζ⟩ := hK fun i => (e i).2.2
  obtain ⟨ξ, hξ, hN⟩ := hn0 ζ
  obtain ⟨G, g1, g2, x, hx, g3⟩ := rs T.lpo h4 (T.lpo.l (hq1 ξ))
  obtain ⟨i, rfl⟩ : x ∈ range e := he ▸ hx
  obtain ⟨⟨u, tu, ζu⟩, -, b1, b2⟩ := g1.dir _ g2 _ g3
  obtain ⟨-, m, hm⟩ := d1 hx
  obtain ⟨u1, w, c1, c2⟩ := ex_of_frc (φ := fun w G => max m (e i).2.1.2.2 ≤ w ∧ w ∈ T.a ξ G ∧
      w ∉ T.a (e i).2.2 G) (ppo _) ((po _).l b1.1) (fun w => (Dec.cst _).and (ppo _)
      ((dec_aa _ w).and (ppo _) ((dec_aa _ w).not (ppo _))))
    ((T.T2 ((hζ i).trans_lt hξ) (T.hec_top ξ)).mono fun G b1 _ => b1 _)
  let t1 : St := (insert (n, w) ((q ξ).2.1.1 ∪ (e i).2.1.1), max (q ξ).2.1.2.1 (e i).2.1.2.1,
    max (q ξ).2.1.2.2 (e i).2.1.2.2)
  have hqn : (q ξ).2.1.2.1 ≤ n := by have := le_max_right (k ξ) (q ξ).2.1.2.1; omega
  obtain ⟨u2, k2, ζ2, c3, -, c4, c5⟩ := T.comb (t := (q ξ).2.1) (t0 := (e i).2.1) (t1 := t1)
    (ζ := (q ξ).2.2) (ζ0 := (e i).2.2) ((po _).tr c1 b1.1) ((po _).tr c1 b2.1) (by
      filter_upwards [b1.2.mono c1, b2.2.mono c1, c2] with G f1 f2 f3 f4
      have f1 := (f1 f4).1; have f2 := (f2 f4).1; have f3 := f3 f4
      refine ⟨⟨le_max_left _ _, le_max_left _ _, fun x hx => ?_, fun x hx hx' hn => ?_⟩,
        ⟨le_max_right _ _, le_max_right _ _, fun x hx => ?_, fun x hx hx' hn => ?_⟩⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
      · have hx2 : x ∈ insert (n, w) ((q ξ).2.1.1 ∪ (e i).2.1.1) := hx
        rcases Finset.mem_insert.1 hx2 with rfl | hx
        · exact absurd hn (not_lt.2 hqn)
        rcases Finset.mem_union.1 hx with hx | hx
        · exact absurd hx hx'
        · exact f1.2.2.2 x (f2.2.2.1 hx) hx' hn
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
      · have hx2 : x ∈ insert (n, w) ((q ξ).2.1.1 ∪ (e i).2.1.1) := hx
        rcases Finset.mem_insert.1 hx2 with rfl | hx
        · exact ⟨f3.2.2, (le_max_right _ _).trans f3.1⟩
        rcases Finset.mem_union.1 hx with hx | hx
        · exact f2.2.2.2 x (f1.2.2.1 hx) hx' hn
        · exact absurd hx hx')
  obtain ⟨G', _, f1, ⟨⟨f2, f3⟩, f4⟩, f5⟩ := rs T.lpo (((hq2 ξ).mono c4 |>.and (hm.mono c5)).and
    (T.frcR (c2.mono c3)) |>.and (T.Ytot ξ)) (T.lpo.l c4)
  obtain ⟨v, hv⟩ := f5 n
  have f6 : v ≤ m := f2 f1 n (by have := le_max_left (k ξ) (q ξ).2.1.2.1; omega) v m (f3 f1) hv
  have f7 : w < v := hv.1 w ⟨_, f1, Finset.mem_insert_self _ _⟩ (f4 f1).2.1
  have f8 := (le_max_left _ _).trans (f4 f1).1
  omega

end Tk
end
end QB
namespace QB
open Filter Set
section
variable {C Cd K Θ : Type} [LinearOrder C] [WellFoundedLT C]
variable [LinearOrder K] [LinearOrder Θ] {S : Sys C Cd ZZ (K × K)} (T : Tk (Θ := Θ) S)
open Sys

def io (n : ℕ) : ZZ := (n, (0, ∅), (∅, 0, 0))
theorem io_inj : Function.Injective io := fun _ _ h => congrArg Prod.fst h

namespace Tk
include T
def Ac (i : Θ) (G : Set Cd) : Set ℕ := {n | io n ∈ S.gs (T.coh i) G}

theorem sf [Nonempty K] (F : Finset Θ) : ∀ c, (∀ i ∈ F, T.coh i < c) → ∀ᶠ G in ae (S.Le c),
    ∀ k, ∃ n, k < n ∧ ∀ i ∈ F, n ∈ T.Ac i G := by
  classical
  obtain ⟨ζ⟩ := ‹Nonempty K›
  induction F using Finset.induction_on_max with
  | empty => exact fun c _ => Eventually.of_forall fun G k => ⟨k + 1, by omega, by simp⟩
  | insert i F hF ih =>
    intro c hc
    have hd : T.coh i < c := hc i (Finset.mem_insert_self _ _)
    have h1 := ih (T.coh i) fun j hj => T.coh_mono (hF j hj)
    refine eventually_countable_forall.2 fun k => ?_
    have h2 := Gpos hd (ζ, ζ) (θ := fun z G => ∃ n, (k < n ∧ z = io n) ∧ ∀ j : F, n ∈ T.Ac j G)
      (fun z => Dec.ex fun n => (Dec.cst _).and (ppo _) (Dec.all (ppo _) fun j => dec_gs _)) (by
        filter_upwards [h1] with G b1 J hJ
        rw [T.spCoh] at hJ
        obtain ⟨N, hN⟩ := (hJ.preimage (io_inj.injOn)).bddAbove
        obtain ⟨n, hn, h⟩ := b1 (max k N)
        refine ⟨io n, fun h' => ?_, n, ⟨(le_max_left _ _).trans_lt hn, rfl⟩, fun j => h j j.2⟩
        have := hN (show n ∈ io ⁻¹' J from h')
        have := le_max_right k N
        omega)
    filter_upwards [h2, ae_fl] with G ⟨z, b1, n, ⟨b2, b3⟩, b4⟩ b5
    refine ⟨n, b2, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact show io n ∈ _ from b3 ▸ b1
    · have := b4 ⟨j, hj⟩
      simp only [Ac, mem_setOf_eq] at this ⊢
      rwa [gs_up (T.coh_mono (hF j hj)) hd.le b5] at this

theorem cd [Nonempty K] {i j : Θ} (h : i < j) {c : C} (hc : T.coh j < c) : ∀ᶠ G in ae (S.Le c),
    ∃ n, n ∈ T.Ac i G ∧ n ∉ T.Ac j G := by
  refine ae_dn (ppo c) fun p hp => ?_
  have hv := le_self.1 hp
  have h1 : frc (S.Le (T.coh j)) p fun G => ∃ n, io n ∉ S.E p (T.coh j) ∧ n ∈ T.Ac i G := by
    filter_upwards [T.sf {i} (T.coh j) (by simpa using T.coh_mono h)] with G b1 _
    obtain ⟨N, hN⟩ := ((S.E p (T.coh j)).finite_toSet.preimage (io_inj.injOn)).bddAbove
    obtain ⟨n, hn, b2⟩ := b1 N
    exact ⟨n, fun h' => absurd (hN h') (not_le.2 hn), b2 i (by simp)⟩
  obtain ⟨q, n, h2, h3⟩ := ex_of_frc (ppo _) (le_self.2 (hv.mono hc.le))
    (fun n => (Dec.cst _).and (ppo _) (dec_gs _)) h1
  have hn : io n ∉ S.E p (T.coh j) := by
    obtain ⟨G, _, g2, g3⟩ := rs (po _) h3 ((po _).l h2)
    exact (g3 g2).1
  obtain ⟨u, b1, b2, b3⟩ := neg1 hc (fun e G => by rw [T.spCoh]; exact finite_singleton _) hv h2 hn
  refine ⟨u, b1, ?_⟩
  filter_upwards [frc_up hc.le (h3.mono b2), b3, ae_fl] with G c1 c2 c3 c4
  have c5 : io n ∈ S.gs (T.coh i) (S.up (T.coh j) G) := (c1 c4).2
  rw [gs_up (T.coh_mono h) hc.le c3] at c5
  exact ⟨n, c5, c2 c4⟩

theorem HHtop [Nonempty K] [Nonempty Θ] [NoMaxOrder Θ] (hΘ : ∀ i : Θ, (Iio i).Countable) :
    HH S T.Ac T.top := by
  obtain ⟨ζ⟩ := ‹Nonempty K›
  have hne : {d | ∀ i, T.coh i < d}.Nonempty := ⟨T.hec ζ, fun i => T.coh_hec i ζ⟩
  let c0 := (wellFounded_lt (α := C)).min _ hne
  have h1 : ∀ i, T.coh i < c0 := (wellFounded_lt (α := C)).min_mem _ hne
  have h2 : ∀ d < c0, ∃ i, d ≤ T.coh i := by
    intro d hd
    by_contra hcon
    push Not at hcon
    exact (wellFounded_lt (α := C)).not_lt_min _ (show d ∈ {d | ∀ i, T.coh i < d} from hcon) hd
  have h3 : c0 ≤ T.top := by
    by_contra hcon
    exact (wellFounded_lt (α := C)).not_lt_min _ (show T.top ∈ {d | ∀ i, T.coh i < d} from
      fun i => (T.coh_hec i ζ).trans (T.hec_top ζ)) (not_le.1 hcon)
  refine hall (S := S) (A := T.Ac) (c0 := c0) ⟨fun c _ i n => dec_gs _, fun c d h4 h5 G hG i => ?_⟩ (fun d hd e G J J0 h4 h5 h6 => ?_)
    (hbase hΘ T.coh_mono h1 h2 T.spCoh io_inj) T.top h3
  · simp only [Ac, gs_up ((h1 i).trans_le h4) h5 hG]
  · obtain ⟨b, α, y, Q, h7⟩ := T.spId d (fun i => (h1 i).trans_le hd) e G
    rw [h7] at h4 h5 ⊢
    exact Id.clo J J0 h4 h5 h6

end Tk

namespace RB
variable {P : Type} {r : P → P → Prop} [hr : Fact (Po r)]

theorem ev_fn {f : ℕ → ℕ → RB r} (hf : BV.IsFn f) :
    (∀ n, ∀ᶠ G in ae r, ∃ m, ev (f n m) G) ∧
    ∀ n, ∀ᶠ G in ae r, ∀ m m', ev (f n m) G → ev (f n m') G → m = m' := by
  constructor
  · intro n
    filter_upwards [ev_iSup (f n), ev_top (r := r)] with G h1 h2
    rw [hf.tot n] at h1; exact h1.1 h2
  · intro n
    refine eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun m' => ?_
    by_cases h : m = m'
    · exact Eventually.of_forall fun _ _ _ => h
    have h1 : f n m ⊓ f n m' = ⊥ := by
      by_contra hcon
      obtain ⟨U, hU⟩ := BV.exists_ult hcon
      exact h (hf.uniq U n m m' (U.mono inf_le_left hU) (U.mono inf_le_right hU))
    filter_upwards [ev_inf (f n m) (f n m'), ev_bot (r := r)] with G h2 h3 h4 h5
    rw [h1] at h2; exact absurd (h2.2 ⟨h4, h5⟩) h3

theorem mk_fn {φ : ℕ → ℕ → Set P → Prop} (hd : ∀ n m, Dec r (φ n m))
    (h1 : ∀ᶠ G in ae r, ∀ n, ∃ m, φ n m G) (h2 : ∀ n m m' G, φ n m G → φ n m' G → m = m') :
    BV.IsFn fun n m => val r (φ n m) where
  tot n := eq_top (by
    filter_upwards [ev_iSup fun m => val r (φ n m), h1,
      eventually_countable_forall.2 fun m => ev_val (hd n m)] with G b1 b2 b3
    obtain ⟨m, hm⟩ := b2 n
    exact b1.2 ⟨m, (b3 m).2 hm⟩)
  uniq V n m m' a1 a2 := by
    by_contra h
    have : val r (φ n m) ⊓ val r (φ n m') = ⊥ := eq_bot (by
      filter_upwards [ev_inf (val r (φ n m)) (val r (φ n m')), ev_val (hd n m), ev_val (hd n m')]
        with G b1 b2 b3 b4
      rw [b1, b2, b3] at b4; exact h (h2 n m m' G b4.1 b4.2))
    exact V.bot (this ▸ V.inf a1 a2)

theorem ev_dom (f g : ℕ → ℕ → RB r) : ∀ᶠ G in ae r, ev (BV.dom f g) G ↔
    ∃ k, ∀ n, k < n → ∀ v m, ev (f n v) G → ev (g n m) G → v ≤ m := by
  have h1 : ∀ k, ∀ᶠ G in ae r, ev (BV.domK f g k) G ↔
      ∀ n, k < n → ∀ v m, ev (f n v) G → ev (g n m) G → v ≤ m := by
    intro k
    filter_upwards [ev_iInf fun p : {p : ℕ × ℕ × ℕ // k < p.1 ∧ p.2.2 < p.2.1} =>
        (f p.1.1 p.1.2.1 ⊓ g p.1.1 p.1.2.2)ᶜ,
      eventually_countable_forall.2 fun p : ℕ × ℕ × ℕ => ev_compl (f p.1 p.2.1 ⊓ g p.1 p.2.2),
      eventually_countable_forall.2 fun p : ℕ × ℕ × ℕ => ev_inf (f p.1 p.2.1) (g p.1 p.2.2)]
      with G b1 b2 b3
    rw [BV.domK, b1]
    constructor
    · intro h n hn v m h2 h3
      by_contra h4
      have h5 := h ⟨(n, v, m), hn, not_le.1 h4⟩
      rw [b2 (n, v, m), b3 (n, v, m)] at h5
      exact h5 ⟨h2, h3⟩
    · rintro h ⟨⟨n, v, m⟩, h2, h3⟩
      rw [b2 (n, v, m), b3 (n, v, m)]
      exact fun h4 => absurd (h n h2 v m h4.1 h4.2) (not_le.2 h3)
  filter_upwards [ev_iSup (BV.domK f g), eventually_countable_forall.2 h1] with G b1 b2
  rw [BV.dom, b1]; exact exists_congr b2

theorem ne_of {φ ψ : ℕ → Set P → Prop} (hd : ∀ n, Dec r (φ n)) (hd' : ∀ n, Dec r (ψ n))
    (h : ∀ᶠ G in ae r, ∃ n, ¬ (φ n G ↔ ψ n G)) :
    (⨅ n, (val r (φ n) ⇨ val r (ψ n)) ⊓ (val r (ψ n) ⇨ val r (φ n))) = ⊥ := by
  refine eq_bot ?_
  filter_upwards [h, ev_iInf fun n => (val r (φ n) ⇨ val r (ψ n)) ⊓ (val r (ψ n) ⇨ val r (φ n)),
    eventually_countable_forall.2 fun n => ev_inf (val r (φ n) ⇨ val r (ψ n)) (val r (ψ n) ⇨ val r (φ n)),
    eventually_countable_forall.2 fun n => ev_himp (val r (φ n)) (val r (ψ n)),
    eventually_countable_forall.2 fun n => ev_himp (val r (ψ n)) (val r (φ n)),
    eventually_countable_forall.2 fun n => ev_val (hd n),
    eventually_countable_forall.2 fun n => ev_val (hd' n)] with G ⟨n, b0⟩ b1 b2 b3 b4 b5 b6 b7
  have h1 := b1.1 b7 n
  rw [b2, b3, b4, b5, b6] at h1
  exact b0 ⟨h1.1, h1.2⟩

theorem ev_lt (P' : ℕ → RB r) (k : ℕ) : ∀ᶠ G in ae r, ev (⨆ n, ⨆ _ : k < n, P' n) G ↔
    ∃ n, k < n ∧ ev (P' n) G := by
  have h2 : ∀ n, ∀ᶠ G in ae r, ev (⨆ _ : k < n, P' n) G ↔ k < n ∧ ev (P' n) G := fun n => by
    by_cases h : k < n
    · rw [iSup_pos h]; exact Eventually.of_forall fun G => by simp only [h, true_and]
    · rw [iSup_neg h]; filter_upwards [ev_bot (r := r)] with G b1
      exact ⟨fun h' => absurd h' b1, fun h' => absurd h'.1 h⟩
  filter_upwards [ev_iSup fun n => ⨆ _ : k < n, P' n, eventually_countable_forall.2 h2] with G b1 b2
  exact b1.trans (exists_congr b2)
theorem ev_gt (P' : ℕ → RB r) (k : ℕ) : ∀ᶠ G in ae r, ev (⨅ n, ⨅ _ : k < n, P' n) G ↔
    ∀ n, k < n → ev (P' n) G := by
  have h2 : ∀ n, ∀ᶠ G in ae r, ev (⨅ _ : k < n, P' n) G ↔ (k < n → ev (P' n) G) := fun n => by
    by_cases h : k < n
    · rw [iInf_pos h]; exact Eventually.of_forall fun G => by simp only [h, true_imp_iff]
    · rw [iInf_neg h]; filter_upwards [ev_top (r := r)] with G b1
      exact ⟨fun _ h' => absurd h' h, fun _ => b1⟩
  filter_upwards [ev_iInf fun n => ⨅ _ : k < n, P' n, eventually_countable_forall.2 h2] with G b1 b2
  exact b1.trans (forall_congr' b2)
end RB

open RB in
include T in
theorem Tk.alg [Nonempty K] [Nonempty Θ] [NoMaxOrder Θ] [NoMaxOrder K] [Uncountable Θ]
    (hΘ : ∀ i : Θ, (Iio i).Countable) (hK : ∀ F : (Θ × ℕ × ℕ) × ℕ → K, ∃ ξ, ∀ i, F i ≤ ξ)
    (i : Θ → K) (hi : Function.Injective i) (seg : ∀ ξ : K, ∃ s : Θ → K, ∀ η < ξ, ∃ θ, s θ = η) :
    ∃ (𝔹 : Type) (_ : CompleteBooleanAlgebra 𝔹) (_ : Nontrivial 𝔹), Nonempty (BV.Alg 𝔹 Θ K) := by
  classical
  haveI hF : Fact (Po T.LR) := ⟨T.lppo⟩
  obtain ⟨θ0⟩ := ‹Nonempty Θ›
  have hKn : ∀ F : ℕ → K, ∃ ξ, ∀ i, F i ≤ ξ := fun F => by
    obtain ⟨ξ, h⟩ := hK fun x => F x.2
    exact ⟨ξ, fun n => h ((θ0, 0, 0), n)⟩
  have hKt : ∀ F : Θ → K, ∃ ξ, ∀ i, F i ≤ ξ := fun F => by
    obtain ⟨ξ, h⟩ := hK fun x => F x.1.1
    exact ⟨ξ, fun n => h ((n, 0, 0), 0)⟩
  obtain ⟨ζ0⟩ := ‹Nonempty K›
  obtain ⟨p0, hp0⟩ : ∃ p, T.LR p p := by
    obtain ⟨o, ho, hE, hJ⟩ := S.mkc ∅ (fun _ => ∅) (fun _ _ _ => S.bad) (fun _ _ => ⟨rfl, rfl⟩)
    exact ⟨(o, (∅, 0, 0), ζ0), T.lr_self.2 ⟨ho, fun d hd e => by
      rw [hJ]; filter_upwards [ae_fl] with G hG _
      rw [nm_bad hG]; exact S.Sp0 _ _ _⟩⟩
  have hct : ∀ i, T.coh i < T.top := fun i => (T.coh_hec i ζ0).trans (T.hec_top ζ0)
  have dc : ∀ i n, Dec T.LR fun G => n ∈ T.Ac i (pr G) := fun i n => T.dec_pr (dec_gs _)
  have dx : ∀ ξ n, Dec T.LR fun G => n ∈ T.a ξ (pr G) := fun i n => T.dec_pr (dec_aa _ _)
  refine ⟨RB T.LR, inferInstance, ⟨⟨⊥, ⊤, fun h => ?_⟩⟩, ⟨{
    c := fun θ n => val T.LR fun G => n ∈ T.Ac θ (pr G)
    y := fun ξ j k => val T.LR (T.Y ξ j k)
    x := fun ξ n => val T.LR fun G => n ∈ T.a ξ (pr G)
    i := i
    i_inj := hi
    seg := seg
    y_fn := fun ξ => mk_fn (T.dY ξ) (T.Ytot ξ) fun n m m' G h1 h2 => ?_
    c_ne := fun θ θ' h => ne_of (dc θ) (dc θ') ?_
    x_ne := fun ξ η h => ne_of (dx ξ) (dx η) ?_
    y_ne := fun ξ η h => eq_bot ?_
    bound := fun f hf => ?_
    unb := fun g hg => ?_
    sfip := fun F k => eq_top ?_
    nopi := fun P => ?_
    qset := fun A => ?_ }⟩⟩
  · obtain ⟨G, -, -, h1, h2⟩ := rs T.lpo ((ev_bot (r := T.LR)).and ev_top) hp0
    rw [← h] at h2; exact h1 h2
  · rcases lt_trichotomy m m' with h | h | h
    · exact absurd h1.1 (h2.2 m h)
    · exact h
    · exact absurd h2.1 (h1.2 m' h)
  · rcases lt_or_gt_of_ne h with h | h
    · filter_upwards [T.tendR.eventually (T.cd h (hct _))] with G ⟨n, h1, h2⟩
      exact ⟨n, fun h3 => h2 (h3.1 h1)⟩
    · filter_upwards [T.tendR.eventually (T.cd h (hct _))] with G ⟨n, h1, h2⟩
      exact ⟨n, fun h3 => h2 (h3.2 h1)⟩
  · filter_upwards [T.tendR.eventually (T.a_ne h T.hec_top)] with G h1
    by_contra hcon
    push Not at hcon
    exact h1 (Set.ext hcon)
  · have h2 : ∀ᶠ G in ae T.LR, ∃ j k, T.Y ξ j k G ∧ ¬ T.Y η j k G := by
      rcases lt_or_gt_of_ne h with h | h
      · filter_upwards [T.Yne h, T.Ytot ξ] with G ⟨j, h1⟩ h2
        obtain ⟨k, hk⟩ := h2 j
        exact ⟨j, k, hk, h1 k hk⟩
      · filter_upwards [T.Yne h, T.Ytot ξ] with G ⟨j, h1⟩ h2
        obtain ⟨k, hk⟩ := h2 j
        exact ⟨j, k, hk, fun h3 => h1 k h3 hk⟩
    filter_upwards [h2, ev_iInf fun p : ℕ × ℕ => (val T.LR (T.Y ξ p.1 p.2) ⇨ val T.LR (T.Y η p.1 p.2)),
      eventually_countable_forall.2 fun p : ℕ × ℕ => ev_himp (val T.LR (T.Y ξ p.1 p.2)) (val T.LR (T.Y η p.1 p.2)),
      eventually_countable_forall.2 fun p : ℕ × ℕ => ev_val (T.dY ξ p.1 p.2),
      eventually_countable_forall.2 fun p : ℕ × ℕ => ev_val (T.dY η p.1 p.2)]
      with G ⟨j, k, b1, b2⟩ b3 b4 b5 b6 b7
    have h3 := b3.1 b7 (j, k)
    rw [b4 (j, k), b5 (j, k), b6 (j, k)] at h3
    exact b2 (h3 b1)
  · obtain ⟨g, g1, g2, g3, g4⟩ := T.bound hK (fun θ n m => ev (f θ n m)) (fun _ _ _ => dec_ev _)
      (fun θ n => (ev_fn (hf θ)).1 n) (fun θ n => (ev_fn (hf θ)).2 n)
    refine ⟨fun n m => val T.LR (g n m), mk_fn g1 g2 g3, fun θ => eq_top ?_⟩
    filter_upwards [g4 θ, ev_dom (f θ) fun n m => val T.LR (g n m),
      eventually_countable_forall.2 fun p : ℕ × ℕ => ev_val (g1 p.1 p.2)] with G ⟨N, b1⟩ b2 b3
    exact b2.2 ⟨N, fun n hn v m h1 h2 => b1 n hn.le v m h1 ((b3 (n, m)).1 h2)⟩
  · refine eq_bot' fun p hp hcon => ?_
    obtain ⟨ξ, hξ⟩ := T.unb hKn (fun n m => ev (g n m)) (fun _ _ => dec_ev _)
      (eventually_countable_forall.2 (ev_fn hg).1) p hp
    refine hξ ?_
    filter_upwards [hcon, le_iff.1 (iInf_le (fun ξ => BV.dom (fun j k => val T.LR (T.Y ξ j k)) g) ξ),
      ev_dom (fun j k => val T.LR (T.Y ξ j k)) g,
      eventually_countable_forall.2 fun p : ℕ × ℕ => ev_val (T.dY ξ p.1 p.2)] with G b1 b2 b3 b4 b5
    obtain ⟨k, hk⟩ := b3.1 (b2 (b1 b5))
    exact ⟨k, fun n hn v m h1 h2 => hk n hn v m ((b4 (n, v)).2 h2) h1⟩
  · filter_upwards [T.tendR.eventually (T.sf F T.top fun i _ => hct i),
      ev_lt (fun n => ⨅ θ ∈ F, val T.LR fun G => n ∈ T.Ac θ (pr G)) k,
      eventually_countable_forall.2 fun n => ev_iInf fun θ : F => val T.LR fun G => n ∈ T.Ac θ (pr G),
      eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun θ : F => ev_val (dc θ n)]
      with G b1 b2 b3 b4
    obtain ⟨n, hn, h1⟩ := b1 k
    refine b2.2 ⟨n, hn, ?_⟩
    rw [iInf_subtype']
    exact (b3 n).2 fun θ => (b4 n θ).2 (h1 θ θ.2)
  · refine eq_bot' fun p hp hcon => ?_
    have h1 := T.hfin hKt (A := T.Ac) (fun i n => dec_gs _) (T.HHtop hΘ) (fun G => {n | ev (P n) G})
      fun n => dec_ev (P n)
    refine not_countable (α := Θ) (countable_univ_iff.1 (h1.mono fun θ _ => ?_))
    have h2 : frc T.LR p fun G => (∀ k, ∃ n, k < n ∧ ev (P n) G) ∧
        ∃ m, ∀ n, m < n → ev (P n) G → n ∈ T.Ac θ (pr G) := by
      filter_upwards [hcon, ev_inf (⨅ k, ⨆ n, ⨆ _ : k < n, P n) (⨅ θ, ⨆ k, ⨅ n, ⨅ _ : k < n,
          (P n ⇨ val T.LR fun G => n ∈ T.Ac θ (pr G))),
        ev_iInf fun k => ⨆ n, ⨆ _ : k < n, P n, eventually_countable_forall.2 (ev_lt P),
        le_iff.1 (iInf_le (fun θ => ⨆ k, ⨅ n, ⨅ _ : k < n, (P n ⇨ val T.LR fun G => n ∈ T.Ac θ (pr G))) θ),
        ev_iSup fun k => ⨅ n, ⨅ _ : k < n, (P n ⇨ val T.LR fun G => n ∈ T.Ac θ (pr G)),
        eventually_countable_forall.2 (ev_gt fun n => (P n ⇨ val T.LR fun G => n ∈ T.Ac θ (pr G))),
        eventually_countable_forall.2 fun n => ev_himp (P n) (val T.LR fun G => n ∈ T.Ac θ (pr G)),
        eventually_countable_forall.2 fun n => ev_val (dc θ n)] with G b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
      obtain ⟨c1, c2⟩ := b2.1 (b1 b10)
      refine ⟨fun k => (b4 k).1 (b3.1 c1 k), ?_⟩
      obtain ⟨m, hm⟩ := b6.1 (b5 c2)
      exact ⟨m, fun n hn h => (b9 n).1 ((b8 n).1 ((b7 m).1 hm n hn) h)⟩
    obtain ⟨q, m, h3, h4⟩ := ex_of_frc T.lppo hp (fun m => Dec.all T.lppo fun n =>
      (Dec.cst (m < n)).imp T.lppo ((dec_ev (P n)).imp T.lppo (dc θ n))) (h2.mono' fun _ h => h.2)
    refine ⟨q, T.lpo.l h3, (h2.mono h3).mono' fun G h N => ?_, m + 1, h4.mono' fun G h n h5 h6 =>
      h n (by omega) h5⟩
    obtain ⟨n, h5, h6⟩ := h.1 N
    exact ⟨n, h5.le, h6⟩
  · obtain ⟨U, u1, u2⟩ := T.coding (fun ξ => ev (A ξ)) fun ξ => dec_ev _
    have dU : ∀ n ξ m, Dec T.LR fun G => U n (ini (T.a ξ (pr G)) m) G := fun n ξ m =>
      (Dec.ex fun σ : ℕ × Finset ℕ => (T.dec_pr (T.dec_ini ξ m σ)).and T.lppo (u1 n σ)).congr
        (Eventually.of_forall fun G => by simp)
    have ds : ∀ n ξ, Dec T.LR fun G => ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G := fun n ξ =>
      Dec.all T.lppo fun m => (dU n ξ m).not T.lppo
    refine ⟨fun n ξ => val T.LR fun G => ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G, fun ξ => ?_, fun n ξ => ?_⟩
    · have h1 : ∀ᶠ G in ae T.LR, ev (⨆ n, val T.LR fun G => ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G) G ↔
          ev (A ξ) G := by
        filter_upwards [ev_iSup fun n => val T.LR fun G => ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G, u2 ξ,
          eventually_countable_forall.2 fun n => ev_val (ds n ξ)] with G b1 b2 b3
        rw [b1, b2]; exact exists_congr b3
      exact le_antisymm (le_iff.2 (h1.mono fun G h => h.1)) (le_iff.2 (h1.mono fun G h => h.2))
    · let b : ℕ × (ℕ × Finset ℕ) → RB T.LR := fun x =>
        val T.LR fun G => ini (T.a ξ (pr G)) x.1 = x.2 ∧ U n x.2 G
      have db : ∀ x : ℕ × (ℕ × Finset ℕ), Dec T.LR fun G => ini (T.a ξ (pr G)) x.1 = x.2 ∧ U n x.2 G :=
        fun x => (T.dec_pr (T.dec_ini ξ x.1 x.2)).and T.lppo (u1 n x.2)
      have h1 : (val T.LR fun G => ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G)ᶜ ≤ ⨆ x, b x := le_iff.2 (by
        filter_upwards [ev_compl (val T.LR fun G => ∀ m, ¬ U n (ini (T.a ξ (pr G)) m) G),
          ev_val (ds n ξ), ev_iSup b, eventually_countable_forall.2 fun x => ev_val (db x)]
          with G b1 b2 b3 b4 b5
        rw [b1, b2] at b5
        push Not at b5
        obtain ⟨m, hm⟩ := b5
        exact b3.2 ⟨(m, _), (b4 _).2 ⟨rfl, hm⟩⟩)
      refine h1.trans (iSup_le fun x => le_iSup_of_le x.1 (le_iInf fun η => le_iff.2 ?_))
      filter_upwards [ev_val (db x), ev_himp (val T.LR fun G => ∀ m, ¬ U n (ini (T.a η (pr G)) m) G)
          (⨅ i ∈ Finset.range x.1, ((val T.LR fun G => i ∈ T.a ξ (pr G)) ⇨ val T.LR fun G => i ∈ T.a η (pr G)) ⊓
            ((val T.LR fun G => i ∈ T.a η (pr G)) ⇨ val T.LR fun G => i ∈ T.a ξ (pr G)))ᶜ,
        ev_val (ds n η),
        ev_compl (⨅ i ∈ Finset.range x.1, ((val T.LR fun G => i ∈ T.a ξ (pr G)) ⇨ val T.LR fun G => i ∈ T.a η (pr G)) ⊓
            ((val T.LR fun G => i ∈ T.a η (pr G)) ⇨ val T.LR fun G => i ∈ T.a ξ (pr G))),
        eventually_countable_forall.2 fun i => eventually_all.2 fun h : i ∈ Finset.range x.1 =>
          le_iff.1 (iInf₂_le (f := fun i (_ : i ∈ Finset.range x.1) =>
            ((val T.LR fun G => i ∈ T.a ξ (pr G)) ⇨ val T.LR fun G => i ∈ T.a η (pr G)) ⊓
            ((val T.LR fun G => i ∈ T.a η (pr G)) ⇨ val T.LR fun G => i ∈ T.a ξ (pr G))) i h),
        eventually_countable_forall.2 fun i => ev_inf
          ((val T.LR fun G => i ∈ T.a ξ (pr G)) ⇨ val T.LR fun G => i ∈ T.a η (pr G))
          ((val T.LR fun G => i ∈ T.a η (pr G)) ⇨ val T.LR fun G => i ∈ T.a ξ (pr G)),
        eventually_countable_forall.2 fun i => ev_himp (val T.LR fun G => i ∈ T.a ξ (pr G))
          (val T.LR fun G => i ∈ T.a η (pr G)),
        eventually_countable_forall.2 fun i => ev_himp (val T.LR fun G => i ∈ T.a η (pr G))
          (val T.LR fun G => i ∈ T.a ξ (pr G)),
        eventually_countable_forall.2 fun i => ev_val (dx ξ i),
        eventually_countable_forall.2 fun i => ev_val (dx η i)] with G b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
      obtain ⟨c1, c2⟩ := b1.1 b11
      refine b2.2 fun c3 => b4.2 fun c4 => ?_
      refine b3.1 c3 x.1 ?_
      have h5 : ini (T.a η (pr G)) x.1 = x.2 := by
        rw [← c1]
        refine ini_eq.2 ⟨rfl, fun w => ?_⟩
        rw [(ini_eq.1 (rfl : ini (T.a ξ (pr G)) x.1 = ini (T.a ξ (pr G)) x.1)).2 w]
        refine and_congr_right fun hw => ?_
        have h6 := b5 w (Finset.mem_range.2 hw) c4
        rw [b6, b7, b8, b9, b10] at h6
        exact ⟨h6.1, h6.2⟩
      rw [h5]; exact c2
end
end QB
namespace QB
open Filter Set Cardinal

/-- raw conditions, with coordinates `(kind, task)` -/
inductive Cd (Θ K O : Type) : Type
  | bad : Cd Θ K O
  | mk (m : ℕ) (k : Fin m → Θ ⊕ₗ (K ⊕ₗ ((O × Option K) ⊕ₗ Unit))) (A : Fin m → K → ℕ → Cd Θ K O)
      (B : Fin m → K → ℕ → St × K) (E : Fin m → Finset ZZ) (J : Fin m → ZZ → ℕ → Cd Θ K O) : Cd Θ K O

section
variable {Θ K O : Type}

abbrev Kd (Θ K O : Type) : Type := Θ ⊕ₗ (K ⊕ₗ ((O × Option K) ⊕ₗ Unit))
/-- coordinates -/
def Co (Θ K O : Type) : Type := Kd Θ K O × (K → ℕ → Cd Θ K O) × (K → ℕ → St × K)

abbrev Lv (Θ K O : Type) : Type := Θ ⊕ₗ (K ⊕ₗ (O ⊕ₗ Unit))
def rk (c : Co Θ K O) : Lv Θ K O := match (c.1 : Θ ⊕ (K ⊕ ((O × Option K) ⊕ Unit))) with
  | .inl i => toLex (.inl i)
  | .inr (.inl ζ) => toLex (.inr (toLex (.inl ζ)))
  | .inr (.inr (.inl x)) => toLex (.inr (toLex (.inr (toLex (.inl x.1)))))
  | .inr (.inr (.inr ())) => toLex (.inr (toLex (.inr (toLex (.inr ())))))

def Cw (Θ K O : Type) : Type := Co Θ K O
noncomputable instance : LinearOrder (Cw Θ K O) := by
  classical exact linearOrderOfSTO (WellOrderingRel (α := Cw Θ K O))
instance : WellFoundedLT (Cw Θ K O) := ⟨(WellOrderingRel.isWellOrder (α := Cw Θ K O)).toIsWellFounded.wf⟩

variable [LinearOrder Θ] [LinearOrder K] [LinearOrder O]
def ky (c : Co Θ K O) : Lv Θ K O ×ₗ Cw Θ K O := toLex (rk c, c)
theorem ky_inj : Function.Injective (ky : Co Θ K O → _) := fun _ _ h =>
  congrArg (fun x => (ofLex x).2) h
noncomputable instance : LinearOrder (Co Θ K O) := LinearOrder.lift' ky ky_inj
theorem wfS {α β : Type} [LinearOrder α] [LinearOrder β] [WellFoundedLT α] [WellFoundedLT β] :
    WellFoundedLT (α ⊕ₗ β) := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
theorem wfP {α β : Type} [LinearOrder α] [LinearOrder β] [WellFoundedLT α] [WellFoundedLT β] :
    WellFoundedLT (α ×ₗ β) := ⟨WellFounded.prod_lex wellFounded_lt wellFounded_lt⟩
instance [WellFoundedLT Θ] [WellFoundedLT K] [WellFoundedLT O] : WellFoundedLT (Co Θ K O) := by
  haveI h1 : WellFoundedLT (O ⊕ₗ Unit) := wfS
  haveI h2 : WellFoundedLT (K ⊕ₗ (O ⊕ₗ Unit)) := wfS
  haveI h3 : WellFoundedLT (Lv Θ K O) := wfS
  haveI h4 : WellFoundedLT (Lv Θ K O ×ₗ Cw Θ K O) := wfP
  exact ⟨InvImage.wf ky h4.wf⟩

theorem lt_of_rk {c d : Co Θ K O} (h : rk c < rk d) : c < d :=
  show ky c < ky d from Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
theorem rk_le {c d : Co Θ K O} (h : c ≤ d) : rk c ≤ rk d := by
  by_contra hcon
  exact absurd h (not_le.2 (lt_of_rk (not_le.1 hcon)))

omit [LinearOrder Θ] [LinearOrder K] [LinearOrder O] in
open Classical in
theorem exists_dec : ∃ (su : Cd Θ K O → Finset (Co Θ K O)) (E : Cd Θ K O → Co Θ K O → Finset ZZ)
    (J : Cd Θ K O → Co Θ K O → ZZ → ℕ → Cd Θ K O),
    (∀ p c, c ∉ su p → E p c = ∅ ∧ J p c = fun _ _ => Cd.bad) ∧
    (∀ c, E Cd.bad c = ∅ ∧ J Cd.bad c = fun _ _ => Cd.bad) ∧
    ∀ (s : Finset (Co Θ K O)) (E' : Co Θ K O → Finset ZZ) (J' : Co Θ K O → ZZ → ℕ → Cd Θ K O),
      (∀ c, c ∉ s → E' c = ∅ ∧ J' c = fun _ _ => Cd.bad) → ∃ p, p ≠ Cd.bad ∧ E p = E' ∧ J p = J' := by
  refine ⟨fun p => match p with
      | .bad => ∅
      | .mk m k A B _ _ => Finset.univ.image fun j : Fin m => ((k j, A j, B j) : Co Θ K O),
    fun p c => match p with
      | .bad => ∅
      | .mk m k A B E _ => if h : ∃ j : Fin m, ((k j, A j, B j) : Co Θ K O) = c then E h.choose else ∅,
    fun p c => match p with
      | .bad => fun _ _ => .bad
      | .mk m k A B _ J => if h : ∃ j : Fin m, ((k j, A j, B j) : Co Θ K O) = c then J h.choose
          else fun _ _ => .bad, ?_, fun _ => ⟨rfl, rfl⟩, ?_⟩
  · rintro (_ | ⟨m, k, A, B, E, J⟩) c hc
    · exact ⟨rfl, rfl⟩
    · have h : ¬ ∃ j : Fin m, ((k j, A j, B j) : Co Θ K O) = c := fun ⟨j, hj⟩ =>
        hc (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
      exact ⟨dif_neg h, dif_neg h⟩
  · intro s E' J' h
    let e : Fin s.card → Co Θ K O := fun j => (s.equivFin.symm j).1
    refine ⟨.mk s.card (fun j => (e j).1) (fun j => (e j).2.1) (fun j => (e j).2.2)
      (fun j => E' (e j)) (fun j => J' (e j)), (by intro h; cases h), funext fun c => ?_, funext fun c => ?_⟩
    · by_cases hc : ∃ j, ((e j).1, (e j).2.1, (e j).2.2) = c
      · simp only [dif_pos hc]; exact congrArg E' hc.choose_spec
      · simp only [dif_neg hc]
        refine (h c fun hs => hc ⟨s.equivFin ⟨c, hs⟩, ?_⟩).1.symm
        simp only [e, Equiv.symm_apply_apply]; rfl
    · by_cases hc : ∃ j, ((e j).1, (e j).2.1, (e j).2.2) = c
      · simp only [dif_pos hc]; exact congrArg J' hc.choose_spec
      · simp only [dif_neg hc]
        refine (h c fun hs => hc ⟨s.equivFin ⟨c, hs⟩, ?_⟩).2.symm
        simp only [e, Equiv.symm_apply_apply]; rfl

/-- a tower coordinate -/
def hc0 (ζ : K) : Co Θ K O := (toLex (.inr (toLex (.inl ζ))), fun _ _ => .bad, fun _ _ => ((∅, 0, 0), ζ))

/-- the ideals of the coordinates -/
def Spp (a : K → Set (Cd Θ K O) → Set ℕ) (c : Co Θ K O) (e : K × K) (G : Set (Cd Θ K O)) :
    Set (Set ZZ) := match (c.1 : Θ ⊕ (K ⊕ ((O × Option K) ⊕ Unit))) with
  | .inl _ => {J | J.Finite}
  | .inr (.inl _) => Id ∅ ∅ ∅ (fun _ => False)
  | .inr (.inr (.inl (_, some ξ))) => Id (a ξ G) (a e.2 G) ∅ (fun _ => False)
  | .inr (.inr (.inl (_, none))) => Id ∅ (a e.2 G) (a e.1 G)
      (fun t => ∃ k, c.2.1 e.1 k ∈ G ∧ Ob (a (c.2.2 e.1 k).2 G) t (c.2.2 e.1 k).1)
  | .inr (.inr (.inr _)) => Id ∅ ∅ ∅ (fun _ => False)

theorem exists_tk [WellFoundedLT Θ] [WellFoundedLT K] [WellFoundedLT O] [NoMaxOrder Θ] [NoMaxOrder O]
    [Nonempty O] [Nonempty K] (hO1 : ∀ F : Θ × ℕ × ℕ × ℕ → O, ∃ o, ∀ i, F i < o)
    (hO2 : ∀ F : K × ℕ → O, ∃ o, ∀ i, F i < o) :
    ∃ S : Sys (Co Θ K O) (Cd Θ K O) ZZ (K × K), Nonempty (Tk (Θ := Θ) S) := by
  classical
  obtain ⟨ζ0⟩ := ‹Nonempty K›
  obtain ⟨o0⟩ := ‹Nonempty O›
  obtain ⟨su, E, J, h1, h2, h3⟩ := exists_dec (Θ := Θ) (K := K) (O := O)
  let a : K → Set (Cd Θ K O) → Set ℕ := fun ζ G =>
    {w | ∀ m s t, (w.unpair.1, (m, s), t) ∈ {z | ∃ p ∈ G, z ∈ E p (hc0 ζ)} → w.unpair.2 ≤ m}
  let S : Sys (Co Θ K O) (Cd Θ K O) ZZ (K × K) := {
    ok := fun p => p ≠ Cd.bad
    su := su
    E := E
    J := J
    bad := Cd.bad
    bad_ok := fun h => h rfl
    badt := h2
    triv := h1
    mkc := h3
    Sp := Spp a
    Sp0 := by
      rintro ⟨(i | ζ | ⟨o, _ | ξ⟩ | u), A, B⟩ e G
      · exact finite_empty
      all_goals exact Id.empty _ _ _ _
    SpU := by
      rintro ⟨(i | ζ | ⟨o, _ | ξ⟩ | u), A, B⟩ e G X Y hX hY
      · exact Set.Finite.union hX hY
      all_goals exact Id.union hX hY }
  let B0 : K → ℕ → St × K := fun _ _ => ((∅, 0, 0), ζ0)
  let A0 : K → ℕ → Cd Θ K O := fun _ _ => .bad
  let tl : Lv Θ K O := toLex (.inr (toLex (.inr (toLex (.inr ())))))
  let ol : O → Lv Θ K O := fun o => toLex (.inr (toLex (.inr (toLex (.inl o)))))
  let oc : O → Co Θ K O := fun o => (toLex (.inr (toLex (.inr (toLex (.inl (o, none)))))), A0, B0)
  have hol : ∀ o o', o < o' → ol o < ol o' := fun o o' h =>
    Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inr (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inr
      (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inl h)))))
  have htl : ∀ o, ol o < tl := fun o =>
    Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inr (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inr
      (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.sep _ _)))))
  have hKl : ∀ (ζ : K) o, (toLex (.inr (toLex (.inl ζ))) : Lv Θ K O) < ol o := fun ζ o =>
    Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inr (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.sep _ _)))
  have hΘl : ∀ (i : Θ) y, (toLex (.inl i) : Lv Θ K O) < toLex (.inr y) := fun i y =>
    Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.sep _ _)
  have hne : {c : Co Θ K O | rk c = tl}.Nonempty := ⟨(toLex (.inr (toLex (.inr (toLex (.inr ()))))), A0, B0), rfl⟩
  let top := (wellFounded_lt (α := Co Θ K O)).min _ hne
  have ht : rk top = tl := (wellFounded_lt (α := Co Θ K O)).min_mem _ hne
  have hlow : ∀ d < top, ∃ o, rk d ≤ ol o := by
    rintro ⟨(i | ζ | ⟨o, x⟩ | u), A, B⟩ hd
    · exact ⟨o0, (hΘl i _).le⟩
    · exact ⟨o0, (hKl ζ o0).le⟩
    · exact ⟨o, le_rfl⟩
    · exact absurd hd ((wellFounded_lt (α := Co Θ K O)).not_lt_min _
        (show _ ∈ {c : Co Θ K O | rk c = tl} from rfl))
  have hbt : ∀ d o, rk d = ol o → d < top := fun d o h => lt_of_rk (by rw [h, ht]; exact htl o)
  refine ⟨S, ⟨{
    coh := fun i => (toLex (.inl i), A0, B0)
    hec := hc0
    top := top
    coh_mono := fun i j h => lt_of_rk (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inl h))
    hec_mono := fun i j h => lt_of_rk (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inr
      (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inl h))))
    coh_hec := fun i ζ => lt_of_rk (hΘl i _)
    hec_top := fun ζ => lt_of_rk (by rw [ht]; exact (hKl ζ o0).trans (htl o0))
    lim := fun d hd => by
      obtain ⟨o, ho⟩ := hlow d hd
      obtain ⟨o', ho'⟩ := exists_gt o
      exact ⟨oc o', hbt _ o' rfl, lt_of_rk (ho.trans_lt (hol _ _ ho'))⟩
    spCoh := fun i e G => rfl
    spHec := fun ζ e G => rfl
    spId := by
      rintro ⟨(i | ζ | ⟨o, _ | ξ⟩ | u), A, B⟩ hd e G
      · obtain ⟨j, hj⟩ := exists_gt i
        exact absurd (hd j) (not_lt.2 (lt_of_rk (Sum.Lex.toLex_lt_toLex.2 (Sum.Lex.inl hj))).le)
      all_goals exact ⟨_, _, _, _, rfl⟩
    bnd := fun ξ F hF => by
      choose f hf using fun i => hlow _ (hF i)
      obtain ⟨o, ho⟩ := hO1 f
      let d0 : Co Θ K O := (toLex (.inr (toLex (.inr (toLex (.inl (o, some ξ)))))), A0, B0)
      exact ⟨d0, hbt _ o rfl,
        fun i => (lt_of_rk (d := d0) ((hf i).trans_lt (hol _ _ (ho i)))).le, fun ζ => lt_of_rk (hKl ζ o),
        fun e G => rfl⟩
    cod := fun A B F hF => by
      choose f hf using fun i => hlow _ (hF i)
      obtain ⟨o, ho⟩ := hO2 f
      let d0 : Co Θ K O := (toLex (.inr (toLex (.inr (toLex (.inl (o, none)))))), A, B)
      exact ⟨d0, hbt _ o rfl,
        fun i => (lt_of_rk (d := d0) ((hf i).trans_lt (hol _ _ (ho i)))).le, fun ζ => lt_of_rk (hKl ζ o),
        fun e G => rfl⟩ }⟩⟩
end
end QB
namespace QB
open Filter Set Cardinal

/-- the well-ordered set of type `ℵ_n` -/
abbrev Wt (n : ℕ) : Type := (ℵ_ (n : Ordinal.{0})).ord.ToType

theorem mk_Wt (n : ℕ) : #(Wt n) = ℵ_ (n : Ordinal.{0}) := mk_ord_toType _
theorem wt_nomax (n : ℕ) : NoMaxOrder (Wt n) := Cardinal.noMaxOrder (aleph0_le_aleph _)
theorem wt_iio (n : ℕ) (i : Wt n) : #(Iio i) < ℵ_ (n : Ordinal.{0}) := by
  have h : ord #(Wt n) = Ordinal.type (α := Wt n) (· < ·) := by
    rw [mk_Wt]; exact (Ordinal.type_toType _).symm
  have := mk_Iio_lt i h
  rwa [mk_Wt] at this

theorem wt_bdd (n : ℕ) {I : Type} (hI : #I ≤ ℵ_ (n : Ordinal.{0})) (F : I → Wt (n + 1)) :
    ∃ o, ∀ i, F i < o := by
  haveI := wt_nomax (n + 1)
  by_contra hcon
  push Not at hcon
  have hsucc : ℵ_ ((n + 1 : ℕ) : Ordinal.{0}) = Order.succ (ℵ_ (n : Ordinal.{0})) := by
    rw [Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one, aleph_succ]
  have hreg : (ℵ_ ((n + 1 : ℕ) : Ordinal.{0})).IsRegular := by
    rw [hsucc]; exact isRegular_succ (aleph0_le_aleph _)
  have hlt : #I < ℵ_ ((n + 1 : ℕ) : Ordinal.{0}) := by rw [hsucc]; exact Order.lt_succ_of_le hI
  have h1 : #(⋃ i, Iic (F i)) < ℵ_ ((n + 1 : ℕ) : Ordinal.{0}) :=
    (card_iUnion_lt_iff_forall_of_isRegular hreg hlt).2 fun i => by
      obtain ⟨j, hj⟩ := exists_gt (F i)
      exact (mk_le_mk_of_subset fun x hx => lt_of_le_of_lt hx hj).trans_lt (wt_iio _ j)
  have h2 : (⋃ i, Iic (F i)) = Set.univ := eq_univ_of_forall fun o => by
    obtain ⟨i, hi⟩ := hcon o
    exact mem_iUnion.2 ⟨i, hi⟩
  rw [h2, mk_univ, mk_Wt] at h1
  exact lt_irrefl _ h1

theorem final : type_of% @OMA.S_mo_301240_c2.main := by
  haveI := wt_nomax 1
  haveI := wt_nomax 2
  haveI := wt_nomax 3
  have hne : ∀ n, Nonempty (Wt n) := fun n => by
    rw [← mk_ne_zero_iff, mk_Wt]; exact (aleph_pos _).ne'
  haveI := hne 1; haveI := hne 2; haveI := hne 3
  have h12 : ℵ_ ((1 : ℕ) : Ordinal.{0}) ≤ ℵ_ ((2 : ℕ) : Ordinal.{0}) := aleph_le_aleph.2 (by norm_num)
  have h01 : ∀ n : ℕ, ℵ₀ ≤ ℵ_ (n : Ordinal.{0}) := fun n => aleph0_le_aleph _
  have hc1 : #(Wt 1 × ℕ × ℕ × ℕ) ≤ ℵ_ ((1 : ℕ) : Ordinal.{0}) := by
    simp only [mk_prod, lift_id, mk_Wt, mk_nat, aleph0_mul_aleph0]
    exact (mul_le_max_of_aleph0_le_left (h01 1)).trans (max_le le_rfl (h01 1))
  have hc2 : #((Wt 1 × ℕ × ℕ) × ℕ) ≤ ℵ_ ((1 : ℕ) : Ordinal.{0}) := by
    refine le_trans (le_of_eq ?_) hc1
    exact mk_congr ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodAssoc _ _ _)))
  have hc3 : #(Wt 2 × ℕ) ≤ ℵ_ ((2 : ℕ) : Ordinal.{0}) := by
    simp only [mk_prod, lift_id, mk_Wt, mk_nat]
    exact (mul_le_max_of_aleph0_le_left (h01 2)).trans (max_le le_rfl (h01 2))
  obtain ⟨S, ⟨T⟩⟩ := exists_tk (Θ := Wt 1) (K := Wt 2) (O := Wt 3)
    (fun F => wt_bdd 2 (hc1.trans h12) F) (fun F => wt_bdd 2 hc3 F)
  have hΘ : ∀ i : Wt 1, (Iio i).Countable := fun i => by
    rw [← le_aleph0_iff_set_countable, ← Order.lt_succ_iff, ← aleph_zero, ← aleph_succ]
    refine (wt_iio 1 i).trans_le (le_of_eq ?_)
    congr 1 <;> simp
  haveI : Uncountable (Wt 1) := by
    rw [← aleph0_lt_mk_iff, mk_Wt, ← aleph_zero]
    exact aleph_lt_aleph.2 (by norm_num)
  obtain ⟨⟨i, hi⟩⟩ : Nonempty (Wt 1 ↪ Wt 2) := by
    rw [← Cardinal.le_def, mk_Wt, mk_Wt]; exact h12
  have seg : ∀ ξ : Wt 2, ∃ s : Wt 1 → Wt 2, ∀ η < ξ, ∃ θ, s θ = η := by
    intro ξ
    have h1 : #(Iio ξ) ≤ #(Wt 1) := by
      rw [mk_Wt, ← Order.lt_succ_iff, ← aleph_succ]
      refine (wt_iio 2 ξ).trans_le (le_of_eq ?_)
      congr 1 <;> simp [← Order.succ_eq_add_one, one_add_one_eq_two]
    obtain ⟨⟨f, hf⟩⟩ := h1
    by_cases h : Nonempty (Iio ξ)
    · exact ⟨fun θ => (Function.invFun f θ : Iio ξ), fun η hη => ⟨f ⟨η, hη⟩, by
        show ((Function.invFun f (f ⟨η, hη⟩) : Iio ξ) : Wt 2) = η
        rw [Function.leftInverse_invFun hf ⟨η, hη⟩]⟩⟩
    · exact ⟨i, fun η hη => absurd ⟨⟨η, hη⟩⟩ h⟩
  obtain ⟨𝔹, _, _, ⟨C⟩⟩ := T.alg hΘ (fun F => by
    obtain ⟨o, ho⟩ := wt_bdd 1 hc2 F
    exact ⟨o, fun i => (ho i).le⟩) i hi seg
  exact BV.main_of_alg C

end QB

end BV

theorem OMA.solution : type_of% @OMA.S_mo_301240_c2.main := BV.QB.final

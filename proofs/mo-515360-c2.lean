import OMAStatements.S_mo_515360_c2
import Mathlib

open OMA.S_mo_515360_c2

open CategoryTheory Opposite Simplicial

universe u

namespace OMA.P_mo_515360_c2

theorem z2 (x : ZMod 2) : x + x = 0 := CharTwo.add_self_eq_zero x
theorem two0 : (2 : ZMod 2) = 0 := rfl

theorem dbl (n : ℕ) (F : Fin (n+3) → Fin (n+2) → ZMod 2)
    (h : ∀ a b, F a b = F (a.succAbove b) (b.predAbove a)) : ∑ a, ∑ b, F a b = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (x.1.succAbove x.2, x.2.predAbove x.1)) ?_ ?_ ?_ ?_
  · intro x _
    simp only
    rw [← h]; exact z2 _
  · intro x _ _ hx
    exact Fin.succAbove_ne _ _ (congrArg Prod.fst hx)
  · intro x _; simp
  · intro x _
    ext1
    · simp [Fin.succAbove_succAbove_predAbove]
    · apply Fin.succAbove_right_injective (p := x.1)
      have h1 := Fin.succAbove_succAbove_predAbove x.1 x.2
      have h2 := Fin.succAbove_succAbove_predAbove (x.1.succAbove x.2) (x.2.predAbove x.1)
      simp only at h2 ⊢
      rw [h1] at h2
      exact h2

section base
variable {D : Type u} [Preorder D]

abbrev El (Y : Dᵒᵖ ⥤ SSet.{u}) (x : D) (n : SimplexCategory) : Type u := (Y.obj (op x)).obj (op n)

def rs (Y : Dᵒᵖ ⥤ SSet.{u}) {x y : D} (h : x ≤ y) {n : SimplexCategory} (σ : El Y y n) : El Y x n :=
  (Y.map (homOfLE h).op).app (op n) σ
def sm (S : SSet.{u}) {m n : SimplexCategory} (θ : m ⟶ n) (σ : S.obj (op n)) : S.obj (op m) :=
  S.map θ.op σ
def ap {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) {x : D} {n : SimplexCategory} (σ : El X x n) : El Y x n :=
  (f.app (op x)).app (op n) σ

theorem rs_rfl (Y : Dᵒᵖ ⥤ SSet.{u}) {x : D} (h : x ≤ x) {n} (σ : El Y x n) : rs Y h σ = σ := by
  have : (homOfLE h).op = 𝟙 (op x) := rfl
  simp [rs, this]
theorem rs_rs (Y : Dᵒᵖ ⥤ SSet.{u}) {x y z : D} (h : x ≤ y) (h' : y ≤ z) {n} (σ : El Y z n) :
    rs Y h (rs Y h' σ) = rs Y (h.trans h') σ := by
  have : (homOfLE (h.trans h')).op = (homOfLE h').op ≫ (homOfLE h).op := rfl
  simp [rs, this]
theorem sm_id (S : SSet.{u}) {n} (σ : S.obj (op n)) : sm S (𝟙 n) σ = σ := by simp [sm]
theorem sm_sm (S : SSet.{u}) {m n k : SimplexCategory} (θ : m ⟶ n) (η : n ⟶ k) (σ : S.obj (op k)) :
    sm S θ (sm S η σ) = sm S (θ ≫ η) σ := by simp [sm]
theorem rs_sm (Y : Dᵒᵖ ⥤ SSet.{u}) {x y : D} (h : x ≤ y) {m n} (θ : m ⟶ n) (σ : El Y y n) :
    rs Y h (sm _ θ σ) = sm _ θ (rs Y h σ) :=
  NatTrans.naturality_apply (Y.map (homOfLE h).op) θ.op σ
theorem ap_sm {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) {x : D} {m n} (θ : m ⟶ n) (σ : El X x n) :
    ap f (sm _ θ σ) = sm _ θ (ap f σ) :=
  NatTrans.naturality_apply (f.app (op x)) θ.op σ
theorem ap_rs {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) {x y : D} (h : x ≤ y) {n} (σ : El X y n) :
    ap f (rs X h σ) = rs Y h (ap f σ) := by
  have := congrArg (fun g => NatTrans.app g (op n)) (f.naturality (homOfLE h).op)
  exact ConcreteCategory.congr_hom this σ

abbrev PP := ℕ × Bool
abbrev Ch (D : Type u) [Preorder D] (i : ℕ) := Fin (i+1) →o D
abbrev lst {i : ℕ} (s : Ch D i) : D := s (Fin.last i)
def fc {i : ℕ} (s : Ch D (i+1)) (a : Fin (i+2)) : Ch D i :=
  ⟨fun b => s (a.succAbove b), fun _ _ h => s.monotone ((Fin.strictMono_succAbove a).monotone h)⟩
theorem fc_le {i : ℕ} (s : Ch D (i+1)) (a : Fin (i+2)) : lst (fc s a) ≤ lst s :=
  s.monotone (Fin.le_last _)
theorem fc_ge {i : ℕ} (s : Ch D (i+1)) (a : Fin (i+2)) : s 0 ≤ fc s a 0 :=
  s.monotone (Fin.zero_le _)
theorem fc_fc {i : ℕ} (s : Ch D (i+2)) (a : Fin (i+3)) (b : Fin (i+2)) :
    fc (fc s a) b = fc (fc s (a.succAbove b)) (b.predAbove a) := by
  ext k
  exact congrArg s (Fin.succAbove_succAbove_succAbove_predAbove a b k).symm

/-- cochains on a simplicial set -/
abbrev Co (S : SSet.{u}) := ∀ j : ℕ, S.obj (op ⦋j⦌) → ZMod 2
def dl {S : SSet.{u}} (z : Co S) : Co S := fun j => match j with
  | 0 => fun _ => 0
  | j+1 => fun σ => ∑ b : Fin (j+2), z j (sm S (SimplexCategory.δ b) σ)
theorem dl_add {S : SSet.{u}} (z w : Co S) : dl (z + w) = dl z + dl w := by
  funext j σ; cases j <;> simp [dl, Finset.sum_add_distrib]
theorem dl_dl {S : SSet.{u}} (z : Co S) : dl (dl z) = 0 := by
  funext j σ
  match j with
  | 0 => rfl
  | 1 => simp [dl]
  | j+2 =>
    refine dbl j (fun a b => z j (sm S (SimplexCategory.δ b) (sm S (SimplexCategory.δ a) σ))) ?_
    intro a b
    simp only [sm_sm]
    congr 2
    ext k
    exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove a b k).symm

abbrev CC (Y : Dᵒᵖ ⥤ SSet.{u}) := ∀ (_ : PP) (i : ℕ) (s : Ch D i), Co (Y.obj (op (lst s)))

def dS {Y : Dᵒᵖ ⥤ SSet.{u}} (β : CC Y) : CC Y := fun p i => match i with
  | 0 => fun _ _ _ => 0
  | i+1 => fun s j σ => ∑ a : Fin (i+2), β p i (fc s a) j (rs Y (fc_le s a) σ)
def dF {Y : Dᵒᵖ ⥤ SSet.{u}} (β : CC Y) : CC Y := fun p i s => dl (β p i s)
def dE {Y : Dᵒᵖ ⥤ SSet.{u}} (β : CC Y) : CC Y := fun p i s => β (p.1+1, true) i s + β (p.1+1, false) i s
def dd {Y : Dᵒᵖ ⥤ SSet.{u}} (β : CC Y) : CC Y := dS β + dF β + dE β

variable {Y : Dᵒᵖ ⥤ SSet.{u}}
theorem dS_add (β γ : CC Y) : dS (β + γ) = dS β + dS γ := by
  funext p i s j σ; cases i <;> simp [dS, Finset.sum_add_distrib]
theorem dF_add (β γ : CC Y) : dF (β + γ) = dF β + dF γ := by
  funext p i s; exact dl_add _ _
theorem dE_add (β γ : CC Y) : dE (β + γ) = dE β + dE γ := by
  funext p i s; simp only [dE, Pi.add_apply]; abel
theorem dd_add (β γ : CC Y) : dd (β + γ) = dd β + dd γ := by
  simp only [dd, dS_add, dF_add, dE_add]; abel
theorem cself (β : CC Y) : β + β = 0 := by funext p i s j σ; exact z2 _
theorem ccongr (β : CC Y) (p : PP) {i : ℕ} {s t : Ch D i} (h : s = t) {x : D} (h1 : lst s ≤ x) (h2 : lst t ≤ x)
    (j : ℕ) (σ : El Y x ⦋j⦌) : β p i s j (rs Y h1 σ) = β p i t j (rs Y h2 σ) := by subst h; rfl
theorem dS_dS (β : CC Y) : dS (dS β) = 0 := by
  funext p i s j σ
  match i with
  | 0 => rfl
  | 1 => simp [dS]
  | i+2 =>
    refine dbl i (fun a b => β p i (fc (fc s a) b) j (rs Y (fc_le _ b) (rs Y (fc_le s a) σ))) ?_
    intro a b
    simp only [rs_rs]
    exact ccongr β p (fc_fc s a b) _ _ j σ
theorem dF_dF (β : CC Y) : dF (dF β) = 0 := by funext p i s; exact dl_dl _
theorem dE_dE (β : CC Y) : dE (dE β) = 0 := by
  funext p i s j σ; exact z2 _
theorem dF_dS (β : CC Y) : dF (dS β) = dS (dF β) := by
  funext p i s j σ
  match i, j with
  | 0, 0 => rfl
  | 0, j+1 => simp [dS, dF, dl]
  | i+1, 0 => simp [dS, dF, dl]
  | i+1, j+1 =>
    simp only [dS, dF, dl]
    rw [Finset.sum_comm]
    simp only [rs_sm]
theorem dE_dS (β : CC Y) : dE (dS β) = dS (dE β) := by
  funext p i s j σ; cases i <;> simp [dS, dE, Finset.sum_add_distrib]
theorem dE_dF (β : CC Y) : dE (dF β) = dF (dE β) := by
  funext p i s; simp only [dE, dF, dl_add]
theorem dd_dd (β : CC Y) : dd (dd β) = 0 := by
  have e1 := cself (dS (dF β)); have e2 := cself (dS (dE β)); have e3 := cself (dF (dE β))
  simp only [dd, dS_add, dF_add, dE_add, dS_dS, dF_dF, dE_dE, dF_dS, dE_dS, dE_dF]
  calc _ = (dS (dF β) + dS (dF β)) + (dS (dE β) + dS (dE β)) + (dF (dE β) + dF (dE β)) := by abel
    _ = 0 := by rw [e1, e2, e3]; simp
end base
section R
variable {D : Type u} [Preorder D] (pt : PP → D)

def EE {Y : Dᵒᵖ ⥤ SSet.{u}} (x : D) (β γ : CC Y) : Prop :=
  ∀ p i (s : Ch D i), pt p ≤ s 0 → lst s ≤ x → β p i s = γ p i s

theorem dl_congr0 {S : SSet.{u}} {z w : Co S} (h : z = w) : dl z = dl w := by rw [h]

variable {pt}
theorem EE.sym {Y : Dᵒᵖ ⥤ SSet.{u}} {x : D} {β γ : CC Y} (h : EE pt x β γ) : EE pt x γ β :=
  fun p i s h1 h2 => (h p i s h1 h2).symm
theorem EE.trans {Y : Dᵒᵖ ⥤ SSet.{u}} {x : D} {β γ δ : CC Y} (h : EE pt x β γ) (h' : EE pt x γ δ) :
    EE pt x β δ := fun p i s h1 h2 => (h p i s h1 h2).trans (h' p i s h1 h2)
theorem EE.add {Y : Dᵒᵖ ⥤ SSet.{u}} {x : D} {β γ β' γ' : CC Y} (h : EE pt x β γ) (h' : EE pt x β' γ') :
    EE pt x (β + β') (γ + γ') := fun p i s h1 h2 => by
  simp only [Pi.add_apply, h p i s h1 h2, h' p i s h1 h2]
theorem EE.mono {Y : Dᵒᵖ ⥤ SSet.{u}} {x y : D} {β γ : CC Y} (h : EE pt x β γ) (hy : y ≤ x) : EE pt y β γ :=
  fun p i s h1 h2 => h p i s h1 (h2.trans hy)
theorem EE.of_eq {Y : Dᵒᵖ ⥤ SSet.{u}} {x : D} {β γ : CC Y} (h : β = γ) : EE pt x β γ :=
  fun p i s _ _ => by rw [h]

variable (hpt : ∀ (n : ℕ) (b b' : Bool), pt (n+1, b') ≤ pt (n, b))
include hpt
theorem EE.dd {Y : Dᵒᵖ ⥤ SSet.{u}} {x : D} {β γ : CC Y} (h : EE pt x β γ) : EE pt x (dd β) (dd γ) := by
  intro p i s h1 h2
  have e1 : dS β p i s = dS γ p i s := by
    cases i with
    | zero => rfl
    | succ i =>
      funext j σ
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [h p i (fc s a) (h1.trans (fc_ge s a)) ((fc_le s a).trans h2)]
  have e2 : dF β p i s = dF γ p i s := by simp only [dF, h p i s h1 h2]
  have e3 : dE β p i s = dE γ p i s := by
    simp only [dE]
    rw [h _ i s ((hpt p.1 p.2 true).trans h1) h2, h _ i s ((hpt p.1 p.2 false).trans h1) h2]
  simp only [OMA.P_mo_515360_c2.dd, Pi.add_apply, e1, e2, e3]
omit hpt

variable (L : SSet.{u})
abbrev kP : Dᵒᵖ ⥤ SSet.{u} := (Functor.const Dᵒᵖ).obj L
theorem rs_k {x y : D} (h : x ≤ y) {n} (σ : El (kP (D := D) L) y n) : rs (kP L) h σ = σ := rfl

def sn {i : ℕ} (s : Ch D i) (x : D) (h : lst s ≤ x) : Ch D (i+1) :=
  ⟨Fin.snoc (α := fun _ => D) s x, by
    intro a b
    refine Fin.lastCases ?_ (fun b => ?_) b <;> refine Fin.lastCases ?_ (fun a => ?_) a
    · intro _; exact le_rfl
    · intro _; simp only [Fin.snoc_castSucc, Fin.snoc_last]; exact (s.monotone (Fin.le_last a)).trans h
    · intro h'; exact absurd h' (not_le.mpr (Fin.castSucc_lt_last b))
    · intro h'; simp only [Fin.snoc_castSucc]; exact s.monotone (by simpa using h')⟩
theorem sn_c {i : ℕ} (s : Ch D i) (x : D) (h : lst s ≤ x) (k : Fin (i+1)) : sn s x h (Fin.castSucc k) = s k :=
  Fin.snoc_castSucc (α := fun _ => D) x s k
theorem sn_last {i : ℕ} (s : Ch D i) (x : D) (h : lst s ≤ x) : lst (sn s x h) = x :=
  Fin.snoc_last (α := fun _ => D) x s
theorem sn_zero {i : ℕ} (s : Ch D i) (x : D) (h : lst s ≤ x) : sn s x h 0 = s 0 := sn_c s x h 0
theorem csl {n : ℕ} (a : Fin (n+1)) : (Fin.castSucc a).succAbove (Fin.last n) = Fin.last (n+1) := by
  rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using a.is_le), Fin.succ_last]
theorem fc_sn_last {i : ℕ} (s : Ch D i) (x : D) (h : lst s ≤ x) : fc (sn s x h) (Fin.last _) = s := by
  ext k
  change sn s x h ((Fin.last _).succAbove k) = s k
  rw [Fin.succAbove_last]; exact sn_c s x h k
def cst (x : D) : Ch D 0 := ⟨fun _ => x, fun _ _ _ => le_rfl⟩
theorem fc_sn_zero (s : Ch D 0) (x : D) (h : lst s ≤ x) : fc (sn s x h) (Fin.castSucc 0) = cst x := by
  ext k
  have : k = Fin.last 0 := by ext; simp
  subst this
  change sn s x h ((Fin.castSucc 0).succAbove (Fin.last 0)) = x
  rw [csl]; exact sn_last s x h
theorem fc_sn {i : ℕ} (s : Ch D (i+1)) (x : D) (h : lst s ≤ x) (a : Fin (i+2)) :
    fc (sn s x h) (Fin.castSucc a) = sn (fc s a) x ((fc_le s a).trans h) := by
  ext k
  refine Fin.lastCases ?_ (fun k => ?_) k
  · change sn s x h ((Fin.castSucc a).succAbove (Fin.last _)) = sn (fc s a) x _ (Fin.last _)
    rw [csl]; exact (sn_last s x h).trans (sn_last (fc s a) x _).symm
  · change sn s x h ((Fin.castSucc a).succAbove (Fin.castSucc k)) = sn (fc s a) x _ (Fin.castSucc k)
    rw [Fin.castSucc_succAbove_castSucc, sn_c, sn_c]; rfl

open Classical in
noncomputable def hx (x : D) (β : CC (kP (D := D) L)) : CC (kP (D := D) L) := fun p i s j ℓ =>
  if h : lst s ≤ x then β p (i+1) (sn s x h) j ℓ else 0
abbrev Ph := PP → Co L
def io (φ : Ph L) : CC (kP (D := D) L) := fun p i _ j ℓ => if i = 0 then φ p j ℓ else 0
def ro (x : D) (β : CC (kP (D := D) L)) : Ph L := fun p j ℓ => β p 0 (cst x) j ℓ
def dP (φ : Ph L) : Ph L := fun p => dl (φ p) + (φ (p.1+1, true) + φ (p.1+1, false))

variable {L}
theorem hx_pos {x : D} (β : CC (kP (D := D) L)) (p : PP) {i} (s : Ch D i) (h : lst s ≤ x) :
    hx L x β p i s = fun j ℓ => β p (i+1) (sn s x h) j ℓ := by
  funext j ℓ; simp only [hx, dif_pos h]
theorem hx_add (x : D) (β γ : CC (kP (D := D) L)) : hx L x (β + γ) = hx L x β + hx L x γ := by
  funext p i s j ℓ; simp only [hx, Pi.add_apply]; split_ifs <;> simp
theorem hx_io (x : D) (φ : Ph L) : hx (D := D) L x (io L φ) = 0 := by
  funext p i s j ℓ; simp [hx, io]
theorem hidn (x : D) (β : CC (kP (D := D) L)) (p : PP) (i : ℕ) (s : Ch D i) (h : lst s ≤ x) :
    dd (hx L x β) p i s + hx L x (dd β) p i s = β p i s + io L (ro L x β) p i s := by
  funext j ℓ
  have h1 : dE (hx L x β) p i s j ℓ = dE β p (i+1) (sn s x h) j ℓ := by
    simp only [dE, Pi.add_apply, hx_pos _ _ _ h]
  have h2 : dF (hx L x β) p i s j ℓ = dF β p (i+1) (sn s x h) j ℓ := by
    simp only [dF, hx_pos _ _ _ h]
  have h3 : dS (hx L x β) p i s j ℓ + dS β p (i+1) (sn s x h) j ℓ
      = β p i s j ℓ + io L (ro L x β) p i s j ℓ := by
    have e : dS β p (i+1) (sn s x h) j ℓ = ∑ a : Fin (i+2), β p i (fc (sn s x h) a) j ℓ := rfl
    rw [e, Fin.sum_univ_castSucc, fc_sn_last]
    cases i with
    | zero =>
      have e5 : (∑ a : Fin (0+1), β p 0 (fc (sn s x h) (Fin.castSucc a)) j ℓ)
        = β p 0 (fc (sn s x h) (Fin.castSucc 0)) j ℓ :=
        Fin.sum_univ_one (fun a : Fin 1 => β p 0 (fc (sn s x h) (Fin.castSucc a)) j ℓ)
      rw [e5, fc_sn_zero s x h]
      simp only [dS, io, ro, if_true]; ring
    | succ i =>
      have e2 : dS (hx L x β) p (i+1) s j ℓ = ∑ a : Fin (i+2), hx L x β p i (fc s a) j ℓ := rfl
      rw [e2]
      have e3 : ∀ a : Fin (i+2), hx L x β p i (fc s a) j ℓ = β p (i+1) (fc (sn s x h) (Fin.castSucc a)) j ℓ := by
        intro a; rw [fc_sn, hx_pos _ _ _ ((fc_le s a).trans h)]
      simp only [e3, io, Nat.succ_ne_zero, if_false, add_zero]
      rw [← add_assoc, z2, zero_add]
  have h4 : hx L x (dd β) p i s j ℓ = dd β p (i+1) (sn s x h) j ℓ := by rw [hx_pos _ _ _ h]
  simp only [Pi.add_apply]
  rw [h4]
  simp only [dd, Pi.add_apply]
  rw [h1, h2]
  linear_combination h3 + (dF β p (i+1) (sn s x h) j ℓ + dE β p (i+1) (sn s x h) j ℓ) * two0
theorem io_add (φ ψ : Ph L) : io (D := D) L (φ + ψ) = io L φ + io L ψ := by
  funext p i s j ℓ; simp only [io, Pi.add_apply]; split_ifs <;> simp
theorem dd_io (φ : Ph L) : dd (io (D := D) L φ) = io L (dP L φ) := by
  funext p i s j ℓ
  simp only [dd, Pi.add_apply]
  match i with
  | 0 =>
    have e : dF (io (D := D) L φ) p 0 s j ℓ = dl (φ p) j ℓ := by cases j <;> rfl
    rw [e]; simp [dS, dE, io, dP]
  | 1 =>
    have e : dF (io (D := D) L φ) p 1 s j ℓ = 0 := by cases j <;> simp [dF, dl, io]
    have e2 : ∀ q, io (D := D) L φ q 1 s j ℓ = 0 := fun q => if_neg one_ne_zero
    have e3 : dS (io (D := D) L φ) p 1 s j ℓ = φ p j ℓ + φ p j ℓ := Fin.sum_univ_two _
    have e4 : io (D := D) L (dP L φ) p 1 s j ℓ = 0 := if_neg one_ne_zero
    rw [e, e3, e4, z2]; simp only [dE, Pi.add_apply, e2, add_zero]
  | i+2 =>
    have e : dF (io (D := D) L φ) p (i+2) s j ℓ = 0 := by cases j <;> simp [dF, dl, io]
    rw [e]; simp [dS, dE, io]
theorem ro_dd (x : D) (β : CC (kP (D := D) L)) : ro L x (dd β) = dP L (ro L x β) := by
  funext p j ℓ
  have e : dF β p 0 (cst x) j ℓ = dl (ro L x β p) j ℓ := by cases j <;> rfl
  simp only [ro, dd, Pi.add_apply, e, dP, dE]
  simp [dS]

theorem EE.hx {x : D} {β γ : CC (kP (D := D) L)} (h : EE pt x β γ) : EE pt x (hx L x β) (hx L x γ) := by
  intro p i s h1 h2
  rw [hx_pos _ _ _ h2, hx_pos _ _ _ h2]
  rw [h p (i+1) (sn s x h2) (by rw [sn_zero]; exact h1) (sn_last s x h2).le]
theorem hidE (x : D) (β : CC (kP (D := D) L)) : EE pt x (dd (OMA.P_mo_515360_c2.hx L x β) + OMA.P_mo_515360_c2.hx L x (dd β)) (β + io L (ro L x β)) :=
  fun p i s _ h2 => hidn x β p i s h2
theorem fmla {x : D} {g : CC (kP (D := D) L)} {φ : Ph L} (h : EE pt x (dd g) (io L φ)) :
    EE pt x g (io L (ro L x g) + dd (OMA.P_mo_515360_c2.hx L x g)) := by
  intro p i s h1 h2
  have e := hidE (pt := pt) x g p i s h1 h2
  have e' := h.hx p i s h1 h2
  rw [hx_io] at e'
  simp only [Pi.add_apply, e', Pi.zero_apply, add_zero] at e ⊢
  rw [e]
  funext j ℓ
  simp only [Pi.add_apply]
  linear_combination (- io L (ro L x g) p i s j ℓ) * two0
theorem fmla2 {x : D} {g : CC (kP (D := D) L)} {φ : Ph L} (h : EE pt x (dd g) (io L φ)) (p : PP) (hp : pt p ≤ x) :
    dP L (ro L x g) p = φ p := by
  rw [← ro_dd]
  funext j ℓ
  have := congrFun (congrFun (h p 0 (cst x) hp le_rfl) j) ℓ
  have h2 : io (D := D) L φ p 0 (cst x) j ℓ = φ p j ℓ := if_pos rfl
  exact this.trans h2
end R
section R2
variable {D : Type u} [Preorder D] {pt : PP → D}
theorem lemR (hpt : ∀ (n : ℕ) (b b' : Bool), pt (n+1, b') ≤ pt (n, b)) {L : SSet.{u}}
    (Kp : ∀ j, L.obj (op ⦋j⦌) → Prop) (hK : ∀ j ℓ b, Kp (j+1) ℓ → Kp j (sm L (SimplexCategory.δ b) ℓ))
    {c a b v : D} (hac : a ≤ c) (hbc : b ≤ c) (hva : v ≤ a) (hvb : v ≤ b)
    (hi : ∀ x, x ≤ a → x ≤ b → x ≤ v) (hP : ∀ p, pt p ≤ c → pt p ≤ a ∨ pt p ≤ b)
    (e : CC (kP (D := D) L)) (he : EE pt c (dd e) 0) (hea : EE pt a e 0) (heb : EE pt b e 0)
    (heK : ∀ p i s j ℓ, Kp j ℓ → e p i s j ℓ = 0) :
    ∃ γ : CC (kP (D := D) L), EE pt c (dd γ) e ∧ EE pt a γ 0 ∧ EE pt b γ 0 ∧
      ∀ p i s j ℓ, Kp j ℓ → γ p i s j ℓ = 0 := by
  classical
  have K1 : ∀ x (β : CC (kP (D := D) L)), (∀ p i s j ℓ, Kp j ℓ → β p i s j ℓ = 0) →
      (∀ p i s j ℓ, Kp j ℓ → hx L x β p i s j ℓ = 0) := by
    intro x β h p i s j ℓ hk; simp only [hx]; split_ifs
    · exact h _ _ _ _ _ hk
    · rfl
  have K2 : ∀ (z : Co L), (∀ j ℓ, Kp j ℓ → z j ℓ = 0) → ∀ j ℓ, Kp j ℓ → dl z j ℓ = 0 := by
    intro z h j ℓ hk
    cases j with
    | zero => rfl
    | succ j => exact Finset.sum_eq_zero fun b _ => h _ _ (hK _ _ _ hk)
  have K3 : ∀ (β : CC (kP (D := D) L)), (∀ p i s j ℓ, Kp j ℓ → β p i s j ℓ = 0) →
      (∀ p i s j ℓ, Kp j ℓ → dd β p i s j ℓ = 0) := by
    intro β h p i s j ℓ hk
    have e1 : dS β p i s j ℓ = 0 := by
      cases i with
      | zero => rfl
      | succ i => exact Finset.sum_eq_zero fun b _ => h _ _ _ _ _ hk
    have e2 : dF β p i s j ℓ = 0 := K2 _ (h p i s) _ _ hk
    simp only [dd, Pi.add_apply, e1, e2, dE, h _ _ _ _ _ hk, add_zero]
  have K4 : ∀ (φ : Ph L), (∀ p j ℓ, Kp j ℓ → φ p j ℓ = 0) →
      (∀ p i s j ℓ, Kp j ℓ → io (D := D) L φ p i s j ℓ = 0) := by
    intro φ h p i s j ℓ hk; simp only [io, h _ _ _ hk, ite_self]
  have K5 : ∀ (φ : Ph L), (∀ p j ℓ, Kp j ℓ → φ p j ℓ = 0) → (∀ p j ℓ, Kp j ℓ → dP L φ p j ℓ = 0) := by
    intro φ h p j ℓ hk; simp only [dP, Pi.add_apply, K2 _ (h p) _ _ hk, h _ _ _ hk, add_zero]
  have hle : ∀ (p : PP) b', pt (p.1+1, b') ≤ pt p := fun p b' => hpt p.1 p.2 b'
  let g := hx L c e
  let φ := ro L c e
  have Dg : EE pt c (dd g) (e + io L φ) := by
    intro p i s h1 h2
    have e1 := hidE (pt := pt) c e p i s h1 h2
    have e2 := he.hx p i s h1 h2
    have e3 : hx L c (0 : CC (kP (D := D) L)) = 0 := by funext p i s j ℓ; simp [hx]
    rw [e3] at e2
    simpa only [Pi.add_apply, e2, Pi.zero_apply, add_zero] using e1
  have Dga : EE pt a (dd g) (io L φ) := fun p i s h1 h2 => by
    rw [Dg p i s h1 (h2.trans hac), Pi.add_apply, Pi.add_apply, Pi.add_apply, hea p i s h1 h2]; simp
  have Dgb : EE pt b (dd g) (io L φ) := fun p i s h1 h2 => by
    rw [Dg p i s h1 (h2.trans hbc), Pi.add_apply, Pi.add_apply, Pi.add_apply, heb p i s h1 h2]; simp
  let u1 := ro L a g
  let u2 := ro L b g
  have HA := fmla Dga
  have HB := fmla Dgb
  have Ha2 := fmla2 Dga
  have Hb2 := fmla2 Dgb
  let t := hx L a g + hx L b g
  have Dt : EE pt v (dd t) (io L (u1 + u2)) := by
    intro p i s h1 h2
    have e1 := HA p i s h1 (h2.trans hva)
    have e2 := HB p i s h1 (h2.trans hvb)
    simp only [t, dd_add, io_add]
    funext j ℓ
    have e1 := congrFun (congrFun e1 j) ℓ
    have e2 := congrFun (congrFun e2 j) ℓ
    simp only [Pi.add_apply] at e1 e2 ⊢
    linear_combination e2 - e1 + (dd (hx L b g) p i s j ℓ - io L u1 p i s j ℓ) * two0
  let y := ro L v t
  have Ht := fmla Dt
  have Hy := fmla2 Dt
  let yh : Ph L := fun p => if pt p ≤ v then y p else 0
  let ψ : Ph L := fun p => if pt p ≤ a then u1 p + dP L yh p else u2 p
  have dPc : ∀ (f f' : Ph L) p, f p = f' p → (∀ b', f (p.1+1, b') = f' (p.1+1, b')) → dP L f p = dP L f' p := by
    intro f f' p h1 h2; simp only [dP, h1, h2]
  have dPa : ∀ (f f' : Ph L), dP L (f + f') = dP L f + dP L f' := by
    intro f f'; funext p; simp only [dP, Pi.add_apply, dl_add]; abel
  have dPd : ∀ (f : Ph L), dP L (dP L f) = 0 := by
    intro f; funext p j ℓ
    have := congrFun (dl_dl (f p)) j
    simp only [dP, dl_add, Pi.add_apply, this, Pi.zero_apply]
    linear_combination (dl (f (p.1+1, true)) j ℓ + dl (f (p.1+1, false)) j ℓ + f (p.1+1+1, true) j ℓ
      + f (p.1+1+1, false) j ℓ) * two0
  have psb : ∀ p, pt p ≤ b → ψ p = u2 p := by
    intro p hp
    by_cases ha : pt p ≤ a
    · have hv := hi _ ha hp
      simp only [ψ, if_pos ha]
      have : dP L yh p = dP L y p := dPc _ _ _ (if_pos hv) (fun b' => if_pos ((hle p b').trans hv))
      rw [this, Hy p hv, Pi.add_apply]
      funext j ℓ; simp only [Pi.add_apply]; linear_combination (u1 p j ℓ) * two0
    · simp only [ψ, if_neg ha]
  have Hpsi : ∀ p, pt p ≤ c → dP L ψ p = φ p := by
    intro p hp
    rcases hP p hp with ha | hb
    · have : dP L ψ p = dP L (u1 + dP L yh) p :=
        dPc _ _ _ (if_pos ha) (fun b' => if_pos ((hle p b').trans ha))
      rw [this, dPa, dPd, add_zero]; exact Ha2 p ha
    · have : dP L ψ p = dP L u2 p := dPc _ _ _ (psb p hb) (fun b' => psb _ ((hle p b').trans hb))
      rw [this]; exact Hb2 p hb
  have ioc : ∀ (f f' : Ph L) p i (s : Ch D i), f p = f' p → io L f p i s = io L f' p i s := by
    intro f f' p i s h; funext j ℓ; simp only [io, h]
  have mle : ∀ {i} (s : Ch D i), s 0 ≤ lst s := fun s => s.monotone (Fin.zero_le _)
  let A := hx L a g + io L yh
  let B := hx L b g
  let γ0 := g + io L ψ
  have GA : EE pt a γ0 (dd A) := by
    intro p i s h1 h2
    have e1 := HA p i s h1 h2
    simp only [γ0, A, dd_add, dd_io, Pi.add_apply]
    rw [ioc ψ (u1 + dP L yh) p i s (if_pos (h1.trans ((mle s).trans h2))), io_add]
    funext j ℓ
    have e1 := congrFun (congrFun e1 j) ℓ
    simp only [Pi.add_apply] at e1 ⊢
    linear_combination e1 + (io L u1 p i s j ℓ) * two0
  have GB : EE pt b γ0 (dd B) := by
    intro p i s h1 h2
    have e1 := HB p i s h1 h2
    simp only [γ0, B, Pi.add_apply]
    rw [ioc ψ u2 p i s (psb p (h1.trans ((mle s).trans h2)))]
    funext j ℓ
    have e1 := congrFun (congrFun e1 j) ℓ
    simp only [Pi.add_apply] at e1 ⊢
    linear_combination e1 + (io L u2 p i s j ℓ) * two0
  have Dg0 : EE pt c (dd γ0) e := by
    intro p i s h1 h2
    have e1 := Dg p i s h1 h2
    simp only [γ0, dd_add, dd_io, Pi.add_apply]
    rw [ioc _ φ p i s (Hpsi p (h1.trans ((mle s).trans h2)))]
    funext j ℓ
    have e1 := congrFun (congrFun e1 j) ℓ
    simp only [Pi.add_apply] at e1 ⊢
    linear_combination e1 + (io L φ p i s j ℓ) * two0
  let z : CC (kP (D := D) L) := fun p i s => if lst s ≤ v then hx L v t p i s else 0
  have Hz : EE pt v (dd z) (dd (hx L v t)) := EE.dd hpt fun p i s h1 h2 => if_pos h2
  have HAB : EE pt v (A + dd z) B := by
    intro p i s h1 h2
    have e1 := Ht p i s h1 h2
    have e2 := Hz p i s h1 h2
    simp only [A, B, Pi.add_apply, e2]
    rw [ioc yh y p i s (if_pos (h1.trans ((mle s).trans h2)))]
    funext j ℓ
    have e1 := congrFun (congrFun e1 j) ℓ
    simp only [Pi.add_apply, t] at e1 ⊢
    linear_combination e1 + (io L y p i s j ℓ + dd (hx L v (hx L a g + hx L b g)) p i s j ℓ - hx L b g p i s j ℓ) * two0
  let G : CC (kP (D := D) L) := fun p i s =>
    if lst s ≤ a then (A + dd z) p i s else if lst s ≤ b then B p i s else 0
  have G1 : EE pt a G (A + dd z) := fun p i s h1 h2 => if_pos h2
  have G2 : EE pt b G B := fun p i s h1 h2 => by
    by_cases ha : lst s ≤ a
    · simp only [G, if_pos ha]; exact HAB p i s h1 (hi _ ha h2)
    · simp only [G, if_neg ha, if_pos h2]
  have Ke : ∀ p j ℓ, Kp j ℓ → φ p j ℓ = 0 := fun p j ℓ hk => heK _ _ _ _ _ hk
  have Kg := K1 c e heK
  have Ku1 : ∀ p j ℓ, Kp j ℓ → u1 p j ℓ = 0 := fun p j ℓ hk => Kg _ _ _ _ _ hk
  have Ku2 : ∀ p j ℓ, Kp j ℓ → u2 p j ℓ = 0 := fun p j ℓ hk => Kg _ _ _ _ _ hk
  have Kha := K1 a g Kg
  have Khb := K1 b g Kg
  have Kt : ∀ p i s j ℓ, Kp j ℓ → t p i s j ℓ = 0 := fun p i s j ℓ hk => by
    simp only [t, Pi.add_apply, Kha _ _ _ _ _ hk, Khb _ _ _ _ _ hk, add_zero]
  have Kyh : ∀ p j ℓ, Kp j ℓ → yh p j ℓ = 0 := fun p j ℓ hk => by
    simp only [yh]; split_ifs
    · exact Kt _ _ _ _ _ hk
    · rfl
  have Kψ : ∀ p j ℓ, Kp j ℓ → ψ p j ℓ = 0 := fun p j ℓ hk => by
    simp only [ψ]; split_ifs
    · simp only [Pi.add_apply, Ku1 _ _ _ hk, K5 _ Kyh _ _ _ hk, add_zero]
    · exact Ku2 _ _ _ hk
  have Kz : ∀ p i s j ℓ, Kp j ℓ → z p i s j ℓ = 0 := fun p i s j ℓ hk => by
    simp only [z]; split_ifs
    · exact K1 v t Kt _ _ _ _ _ hk
    · rfl
  have KG : ∀ p i s j ℓ, Kp j ℓ → G p i s j ℓ = 0 := fun p i s j ℓ hk => by
    simp only [G]; split_ifs
    · simp only [A, Pi.add_apply, Kha _ _ _ _ _ hk, K4 _ Kyh _ _ _ _ _ hk, K3 _ Kz _ _ _ _ _ hk, add_zero]
    · exact Khb _ _ _ _ _ hk
    · rfl
  refine ⟨γ0 + dd G, ?_, ?_, ?_, ?_⟩
  · rw [dd_add, dd_dd, add_zero]; exact Dg0
  · refine (GA.add (EE.dd hpt G1)).trans (EE.of_eq ?_)
    have : ∀ X Z : CC (kP (D := D) L), dd X + dd (X + dd Z) = 0 := by
      intro X Z; rw [dd_add X, dd_dd, add_zero, cself]
    exact this _ _
  · refine (GB.add (EE.dd hpt G2)).trans (EE.of_eq ?_)
    rw [cself]
  · intro p i s j ℓ hk
    simp only [γ0, Pi.add_apply, K4 _ Kψ _ _ _ _ _ hk, K3 _ KG _ _ _ _ _ hk, add_zero]
    exact Kg _ _ _ _ _ hk
end R2
section horn
open SSet
/-- clamp insertion -/
def ins {j n : ℕ} (i : Fin (n+1)) (f : Fin (j+1) →o Fin (n+1)) : Fin (j+2) →o Fin (n+1) :=
  ⟨fun a => max ((Fin.cons 0 f : Fin (j+2) → Fin (n+1)) a) (min ((Fin.snoc f (Fin.last n) : Fin (j+2) → Fin (n+1)) a) i), by
    have h1 : Monotone (Fin.cons 0 f : Fin (j+2) → Fin (n+1)) := by
      intro a b
      refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · intro _; exact le_rfl
      · intro _; exact Fin.zero_le _
      · intro h; exact absurd h (by simp [Fin.le_def])
      · intro h; simp only [Fin.cons_succ]; exact f.monotone (Fin.succ_le_succ_iff.mp h)
    have h2 : Monotone (Fin.snoc f (Fin.last n) : Fin (j+2) → Fin (n+1)) := by
      intro a b
      refine Fin.lastCases ?_ (fun b => ?_) b <;> refine Fin.lastCases ?_ (fun a => ?_) a
      · intro _; exact le_rfl
      · intro _; simp only [Fin.snoc_last]; exact Fin.le_last _
      · intro h'; exact absurd h' (not_le.mpr (Fin.castSucc_lt_last b))
      · intro h'; simp only [Fin.snoc_castSucc]; exact f.monotone (Fin.castSucc_le_castSucc_iff.mp h')
    exact fun a b h => max_le_max (h1 h) (min_le_min (h2 h) le_rfl)⟩

def okt {j n : ℕ} (i : Fin (n+1)) (f : Fin (j+1) → Fin (n+1)) (t : Fin (j+2)) : Prop :=
  ∀ k, (t.succAbove k < t → f k ≤ i) ∧ (t < t.succAbove k → i ≤ f k)

theorem ex_t {j n : ℕ} (i : Fin (n+1)) (f : Fin (j+1) →o Fin (n+1)) : ∃ t, okt i f t := by
  classical
  by_cases h : ∃ b, i ≤ f b
  · let S := Finset.univ.filter (fun b => i ≤ f b)
    have hS : S.Nonempty := by obtain ⟨b, hb⟩ := h; exact ⟨b, by simp [S, hb]⟩
    refine ⟨Fin.castSucc (S.min' hS), fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · rw [Fin.succAbove_lt_iff_castSucc_lt] at hk
      by_contra hc
      have : k ∈ S := by simp [S, (not_le.mp hc).le]
      exact absurd (S.min'_le k this) (not_le.mpr (Fin.castSucc_lt_castSucc_iff.mp hk))
    · rw [Fin.lt_succAbove_iff_le_castSucc] at hk
      have h1 : i ≤ f (S.min' hS) := by have := S.min'_mem hS; simpa [S] using this
      exact h1.trans (f.monotone (Fin.castSucc_le_castSucc_iff.mp hk))
  · push Not at h
    refine ⟨Fin.last _, fun k => ⟨fun _ => (h k).le, fun hk => ?_⟩⟩
    exact absurd hk (not_lt.mpr (Fin.le_last _))

theorem ins_t {j n : ℕ} (i : Fin (n+1)) (f : Fin (j+1) →o Fin (n+1)) (t) (ht : okt i f t) : ins i f t = i := by
  have h1 : (Fin.cons 0 f : Fin (j+2) → Fin (n+1)) t ≤ i := by
    revert ht; refine Fin.cases ?_ (fun t => ?_) t
    · intro _; exact Fin.zero_le _
    · intro ht; simp only [Fin.cons_succ]
      exact (ht t).1 (by rw [Fin.succAbove_lt_iff_castSucc_lt]; exact Fin.castSucc_lt_succ)
  have h2 : i ≤ (Fin.snoc f (Fin.last n) : Fin (j+2) → Fin (n+1)) t := by
    revert ht; refine Fin.lastCases ?_ (fun t => ?_) t
    · intro _; simp only [Fin.snoc_last]; exact Fin.le_last _
    · intro ht; simp only [Fin.snoc_castSucc]
      exact (ht t).2 (by rw [Fin.lt_succAbove_iff_le_castSucc])
  change max _ (min _ i) = i
  rw [min_eq_right h2, max_eq_right h1]

theorem ins_s {j n : ℕ} (i : Fin (n+1)) (f : Fin (j+1) →o Fin (n+1)) (t) (ht : okt i f t) (b : Fin (j+1)) :
    ins i f (t.succAbove b) = f b := by
  change max _ (min _ i) = f b
  rcases lt_or_gt_of_ne (Fin.succAbove_ne t b) with h | h
  · have h1 := (ht b).1 h
    rw [Fin.succAbove_lt_iff_castSucc_lt] at h
    rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp only [Fin.snoc_castSucc]
    rw [min_eq_left h1]
    refine max_eq_right ?_
    refine Fin.cases ?_ (fun b => ?_) b
    · exact Fin.zero_le _
    · rw [Fin.castSucc_succ]; simp only [Fin.cons_succ]; exact f.monotone Fin.castSucc_lt_succ.le
  · have h1 := (ht b).2 h
    rw [Fin.lt_succAbove_iff_le_castSucc] at h
    rw [Fin.succAbove_of_le_castSucc _ _ h]
    simp only [Fin.cons_succ]
    exact max_eq_left ((min_le_right _ _).trans h1)

def rf {j n : ℕ} (f : Fin (j+2) →o Fin (n+1)) (b : Fin (j+2)) : Fin (j+1) →o Fin (n+1) :=
  ⟨fun k => f (b.succAbove k), fun _ _ h => f.monotone ((Fin.strictMono_succAbove b).monotone h)⟩

theorem ins_rf {j n : ℕ} (i : Fin (n+1)) (f : Fin (j+2) →o Fin (n+1)) (t) (ht : okt i f t) (b : Fin (j+2)) :
    rf (ins i f) (t.succAbove b) = ins i (rf f b) := by
  have key := Fin.succAbove_succAbove_succAbove_predAbove t b
  have key2 := Fin.succAbove_succAbove_predAbove t b
  have ht' : okt i (rf f b) (b.predAbove t) := by
    intro k
    have hm := Fin.strictMono_succAbove (t.succAbove b)
    constructor
    · intro h
      have := hm h; rw [key, key2] at this
      exact (ht _).1 this
    · intro h
      have := hm h; rw [key, key2] at this
      exact (ht _).2 this
  ext k
  congr 1
  rcases Fin.eq_self_or_eq_succAbove (b.predAbove t) k with h | ⟨k, h⟩
  · subst h
    change ins i f ((t.succAbove b).succAbove (b.predAbove t)) = _
    rw [key2, ins_t _ _ _ ht, ins_t _ _ _ ht']
  · subst h
    change ins i f ((t.succAbove b).succAbove ((b.predAbove t).succAbove k)) = _
    rw [key, ins_s _ _ _ ht, ins_s _ _ _ ht']; rfl

theorem horn_ac (n : ℕ) [NeZero n] (i : Fin (n+1)) (z : Co (Δ[n] : SSet.{u}))
    (hz : ∀ j σ, σ ∈ (Λ[n, i]).obj (op ⦋j⦌) → z j σ = 0) (hd : dl z = 0) :
    ∃ y : Co (Δ[n] : SSet.{u}), (∀ j σ, σ ∈ (Λ[n, i]).obj (op ⦋j⦌) → y j σ = 0) ∧ dl y = z := by
  let F : ∀ {j : ℕ}, (Δ[n] : SSet.{u}).obj (op ⦋j⦌) → (Fin (j+1) →o Fin (n+1)) := fun σ => stdSimplex.asOrderHom σ
  let M : ∀ {j : ℕ}, (Fin (j+1) →o Fin (n+1)) → (Δ[n] : SSet.{u}).obj (op ⦋j⦌) :=
    fun f => stdSimplex.objMk f
  have MF : ∀ {j} (σ : (Δ[n] : SSet.{u}).obj (op ⦋j⦌)), M (F σ) = σ := fun σ => rfl
  have FM : ∀ {j} (f : Fin (j+1) →o Fin (n+1)), F (M f) = f := fun σ => rfl
  have Ms : ∀ {j} (f : Fin (j+2) →o Fin (n+1)) b, sm Δ[n] (SimplexCategory.δ b) (M f) = M (rf f b) := fun f b => rfl
  have mem : ∀ {j} (f : Fin (j+1) →o Fin (n+1)), M f ∈ (Λ[n, i]).obj (op ⦋j⦌) ↔ Set.range f ∪ {i} ≠ Set.univ :=
    fun f => Iff.rfl
  have hins : ∀ {j} (f : Fin (j+1) →o Fin (n+1)), Set.range (ins i f) ∪ {i} = Set.range f ∪ {i} := by
    intro j f
    obtain ⟨t, ht⟩ := ex_t i f
    ext x; constructor
    · rintro (⟨a, rfl⟩ | h)
      · rcases Fin.eq_self_or_eq_succAbove t a with h | ⟨k, h⟩
        · right; rw [h, ins_t _ _ _ ht]; rfl
        · left; rw [h, ins_s _ _ _ ht]; exact ⟨k, rfl⟩
      · right; exact h
    · rintro (⟨a, rfl⟩ | h)
      · left; exact ⟨t.succAbove a, ins_s _ _ _ ht _⟩
      · right; exact h
  refine ⟨fun j σ => z (j+1) (M (ins i (F σ))), fun j σ hσ => hz _ _ ?_, ?_⟩
  · rw [mem, hins]; exact hσ
  · funext j σ
    obtain ⟨f, rfl⟩ : ∃ f, σ = M f := ⟨F σ, (MF σ).symm⟩
    obtain ⟨t, ht⟩ := ex_t i f
    have hd' : ∑ a : Fin (j+2), z j (M (rf (ins i f) a)) = 0 := congrFun (congrFun hd (j+1)) (M (ins i f))
    rw [Fin.sum_univ_succAbove _ t] at hd'
    have e0 : rf (ins i f) t = f := by ext k; congr 1; exact ins_s _ _ _ ht k
    rw [e0] at hd'
    match j with
    | 0 =>
      have e1 : M (rf (ins i f) (t.succAbove 0)) ∈ (Λ[n, i]).obj (op ⦋0⦌) := by
        rw [mem]
        have : ∀ k, rf (ins i f) (t.succAbove 0) k = i := by
          intro k
          have h3 := Fin.succAbove_ne (t.succAbove 0) k
          change ins i f ((t.succAbove 0).succAbove k) = i
          rcases Fin.eq_self_or_eq_succAbove t ((t.succAbove 0).succAbove k) with h | ⟨k', h⟩
          · rw [h, ins_t _ _ _ ht]
          · have : k' = 0 := by ext; simp
            rw [this] at h; exact absurd h h3
        intro hu
        have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have hall : ∀ x : Fin (n+1), x = i := by
          intro x
          have : x ∈ Set.range (rf (ins i f) (t.succAbove 0)) ∪ {i} := hu ▸ Set.mem_univ x
          rcases this with ⟨k, hk⟩ | h
          · rw [← hk]; exact this k
          · exact h
        have := (hall 0).trans (hall (Fin.last n)).symm
        have := congrArg Fin.val this
        simp at this; omega
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hd'
      rw [hz _ _ e1, add_zero] at hd'
      rw [hd']; rfl
    | j+1 =>
      have e2 : dl (fun j σ => z (j+1) (M (ins i (F σ)))) (j+1) (M f) = ∑ b : Fin (j+2), z (j+1) (M (rf (ins i f) (t.succAbove b))) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ins_rf _ _ _ ht]; rfl
      rw [e2]
      linear_combination hd' - (z (j+1) (M f)) * two0
end horn
section anod
theorem exh (V : Type u) [AddCommGroup V] [Module (ZMod 2) V] (d : V →ₗ[ZMod 2] V) (dd0 : ∀ x, d (d x) = 0)
    (R : Submodule (ZMod 2) V) (hR : ∀ x ∈ R, d x ∈ R) (hac : ∀ x ∈ R, d x = 0 → ∃ y ∈ R, d y = x) :
    ∃ h : V →ₗ[ZMod 2] V, ∀ x ∈ R, h x ∈ R ∧ d (h x) + h (d x) = x := by
  let dR : R →ₗ[ZMod 2] R := d.restrict hR
  have dR0 : ∀ x, dR (dR x) = 0 := fun x => Subtype.ext (dd0 x)
  obtain ⟨t, ht⟩ := LinearMap.exists_rightInverse_of_surjective dR.rangeRestrict dR.range_rangeRestrict
  have ht' : ∀ x, dR (t x) = x := fun x => congrArg Subtype.val (LinearMap.congr_fun ht x)
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
  have hself : ∀ x : R, x + x = 0 := fun x => by
    have : ((2 : ZMod 2) • x) = 0 := by rw [two0, zero_smul]
    rwa [two_smul] at this
  let q : R →ₗ[ZMod 2] R := LinearMap.id + t ∘ₗ dR.rangeRestrict
  have hq : ∀ x, q x ∈ LinearMap.range dR := by
    intro x
    have : dR (q x) = 0 := by
      change dR (x + t (dR.rangeRestrict x)) = 0
      rw [map_add, ht']; exact hself _
    obtain ⟨y, hy, hy2⟩ := hac (q x) (q x).2 (congrArg Subtype.val this)
    exact ⟨⟨y, hy⟩, Subtype.ext hy2⟩
  let hh : R →ₗ[ZMod 2] R := t ∘ₗ q.codRestrict _ hq
  have key : ∀ x, dR (hh x) + hh (dR x) = x := by
    intro x
    have e1 : dR (hh x) = q x := ht' _
    have e2 : hh (dR x) = t (dR.rangeRestrict x) := by
      change t _ = t _
      congr 1
      apply Subtype.ext
      change dR x + t (dR.rangeRestrict (dR x)) = dR x
      have : dR.rangeRestrict (dR x) = 0 := Subtype.ext (dR0 x)
      rw [this, map_zero, add_zero]
    rw [e1, e2]
    change x + t _ + t _ = x
    rw [add_assoc, hself, add_zero]
  refine ⟨R.subtype ∘ₗ hh ∘ₗ π, fun x hx => ⟨(hh (π x)).2, ?_⟩⟩
  have e1 : π x = ⟨x, hx⟩ := LinearMap.congr_fun hπ ⟨x, hx⟩
  have e2 : π (d x) = dR ⟨x, hx⟩ := LinearMap.congr_fun hπ (dR ⟨x, hx⟩)
  change d (hh (π x)).1 + (hh (π (d x))).1 = x
  rw [e1, e2]
  exact congrArg Subtype.val (key ⟨x, hx⟩)

/-- path object: all cochains -/
def EO (P : (∀ n : SimplexCategory, (∀ j : ℕ, (⦋j⦌ ⟶ n) → ZMod 2) → Prop))
    (hP : ∀ m n (θ : m ⟶ n) z, P n z → P m (fun j η => z j (η ≫ θ))) : SSet.{u} where
  obj n := ULift.{u} {z : ∀ j : ℕ, (⦋j⦌ ⟶ n.unop) → ZMod 2 // P n.unop z}
  map θ := ↾fun z => ⟨⟨fun j η => z.down.1 j (η ≫ θ.unop), hP _ _ _ _ z.down.2⟩⟩
  map_id n := by ext z; simp
  map_comp f g := by ext z; simp

def ddl {n : SimplexCategory} (z : ∀ j : ℕ, (⦋j⦌ ⟶ n) → ZMod 2) : ∀ j : ℕ, (⦋j⦌ ⟶ n) → ZMod 2 := fun j =>
  match j with
  | 0 => fun _ => 0
  | j+1 => fun η => ∑ b : Fin (j+2), z j (SimplexCategory.δ b ≫ η)
theorem ddl_nat {m n : SimplexCategory} (θ : m ⟶ n) (z : ∀ j : ℕ, (⦋j⦌ ⟶ n) → ZMod 2) :
    ddl (fun j η => z j (η ≫ θ)) = fun j η => ddl z j (η ≫ θ) := by
  funext j η; cases j <;> simp [ddl]
theorem ddl_ddl {n : SimplexCategory} (z : ∀ j : ℕ, (⦋j⦌ ⟶ n) → ZMod 2) : ddl (ddl z) = 0 := by
  funext j σ
  match j with
  | 0 => rfl
  | 1 => simp [ddl]
  | j+2 =>
    refine dbl j (fun a b => z j (SimplexCategory.δ b ≫ SimplexCategory.δ a ≫ σ)) ?_
    intro a b
    simp only [← Category.assoc]
    congr 2
    ext k
    exact congrArg Fin.val (Fin.succAbove_succAbove_succAbove_predAbove a b k).symm

def Eo : SSet.{u} := EO (fun _ _ => True) (fun _ _ _ _ _ => trivial)
def Zo : SSet.{u} := EO (fun _ z => ddl z = 0) (fun _ _ θ z h => by rw [ddl_nat, h]; rfl)
def dm : Eo.{u} ⟶ Zo.{u} where
  app n := ↾fun z => ⟨⟨ddl z.down.1, ddl_ddl _⟩⟩
  naturality m n f := by
    ext z
    apply ULift.ext; apply Subtype.ext
    exact ddl_nat f.unop z.down.1

def toE (S : SSet.{u}) (z : Co S) : S ⟶ Eo where
  app n := ↾fun σ => ⟨⟨fun j η => z j (sm S (n := n.unop) η σ), trivial⟩⟩
  naturality m n f := by
    ext σ
    apply ULift.ext; apply Subtype.ext
    funext j η
    exact congrArg (z j) (sm_sm S η f.unop (n := n.unop) (k := m.unop) σ)
def ofE {S : SSet.{u}} (f : S ⟶ Eo) : Co S := fun j σ => (f.app (op ⦋j⦌) σ).down.1 j (𝟙 _)
def ofZ {S : SSet.{u}} (f : S ⟶ Zo) : Co S := fun j σ => (f.app (op ⦋j⦌) σ).down.1 j (𝟙 _)
theorem ofE_sm {S : SSet.{u}} (f : S ⟶ Eo) {n : SimplexCategory} (σ : S.obj (op n)) (j) (η : ⦋j⦌ ⟶ n) :
    ofE f j (sm S η σ) = (f.app (op n) σ).down.1 j η := by
  have := NatTrans.naturality_apply f η.op σ
  change (f.app (op ⦋j⦌) (S.map η.op σ)).down.1 j (𝟙 _) = _
  rw [this]
  exact congrArg ((f.app (op n) σ).down.1 j) (Category.id_comp η)
theorem ofZ_sm {S : SSet.{u}} (f : S ⟶ Zo) {n : SimplexCategory} (σ : S.obj (op n)) (j) (η : ⦋j⦌ ⟶ n) :
    ofZ f j (sm S η σ) = (f.app (op n) σ).down.1 j η := by
  have := NatTrans.naturality_apply f η.op σ
  change (f.app (op ⦋j⦌) (S.map η.op σ)).down.1 j (𝟙 _) = _
  rw [this]
  exact congrArg ((f.app (op n) σ).down.1 j) (Category.id_comp η)
theorem ofE_ext {S : SSet.{u}} {f g : S ⟶ Eo} (h : ofE f = ofE g) : f = g := by
  ext n σ
  apply ULift.ext; apply Subtype.ext
  funext j η
  have e1 := ofE_sm f (n := n.unop) σ j η
  have e2 := ofE_sm g (n := n.unop) σ j η
  exact e1.symm.trans ((by rw [h] : ofE f j (sm S η σ) = _).trans e2)
theorem ofZ_ext {S : SSet.{u}} {f g : S ⟶ Zo} (h : ofZ f = ofZ g) : f = g := by
  ext n σ
  apply ULift.ext; apply Subtype.ext
  funext j η
  have e1 := ofZ_sm f (n := n.unop) σ j η
  have e2 := ofZ_sm g (n := n.unop) σ j η
  exact e1.symm.trans ((by rw [h] : ofZ f j (sm S η σ) = _).trans e2)
theorem ofE_toE {S : SSet.{u}} (z : Co S) : ofE (toE S z) = z := by
  funext j σ; exact congrArg (z j) (sm_id S σ)
theorem ofZ_dm {S : SSet.{u}} (f : S ⟶ Eo) : ofZ (f ≫ dm) = dl (ofE f) := by
  funext j σ
  cases j with
  | zero => rfl
  | succ j =>
    change (∑ b : Fin (j+2), (f.app (op ⦋j+1⦌) σ).down.1 j (SimplexCategory.δ b ≫ 𝟙 _)) = ∑ b : Fin (j+2), ofE f j (sm S (SimplexCategory.δ b) σ)
    refine Finset.sum_congr rfl fun b _ => ?_
    exact ((ofE_sm f σ j (SimplexCategory.δ b)).trans (by simp)).symm
theorem dl_ofZ {S : SSet.{u}} (f : S ⟶ Zo) : dl (ofZ f) = 0 := by
  funext j σ
  cases j with
  | zero => rfl
  | succ j =>
    have h := congrFun (congrFun (f.app (op ⦋j+1⦌) σ).down.2 (j+1)) (𝟙 _)
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) h
    exact (ofZ_sm f σ j (SimplexCategory.δ b)).trans (by simp)
def toZ (S : SSet.{u}) (z : Co S) (h : dl z = 0) : S ⟶ Zo where
  app n := ↾fun σ => ⟨⟨fun j η => z j (sm S (n := n.unop) η σ), by
    funext j η
    cases j with
    | zero => rfl
    | succ j =>
      have := congrFun (congrFun h (j+1)) (sm S (n := n.unop) η σ)
      refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) this
      rw [sm_sm]⟩⟩
  naturality m n f := by
    ext σ
    apply ULift.ext; apply Subtype.ext
    funext j η
    exact congrArg (z j) (sm_sm S η f.unop (n := n.unop) (k := m.unop) σ)
theorem ofZ_toZ {S : SSet.{u}} (z : Co S) (h) : ofZ (toZ S z h) = z := by
  funext j σ; exact congrArg (z j) (sm_id S σ)

def pb {S T : SSet.{u}} (i : S ⟶ T) (z : Co T) : Co S := fun j σ => z j (i.app _ σ)
theorem dl_pb {S T : SSet.{u}} (i : S ⟶ T) (z : Co T) : dl (pb i z) = pb i (dl z) := by
  funext j σ
  cases j with
  | zero => rfl
  | succ j =>
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (z j) (NatTrans.naturality_apply i (SimplexCategory.δ b).op σ)
theorem ext_co {S T : SSet.{u}} (i : S ⟶ T) (hm : ∀ j, Function.Injective (i.app (op ⦋j⦌))) (a : Co S) :
    ∃ a0 : Co T, pb i a0 = a := by
  classical
  refine ⟨fun j σ => if h : ∃ τ, i.app _ τ = σ then a j h.choose else 0, ?_⟩
  funext j τ
  have h : ∃ τ', i.app (op ⦋j⦌) τ' = i.app _ τ := ⟨τ, rfl⟩
  have h2 : h.choose = τ := hm _ h.choose_spec
  simp only [pb, dif_pos h, h2]
theorem horn_inj (n : ℕ) (k : Fin (n+1)) (j : ℕ) : Function.Injective ((Λ[n, k] : (Δ[n] : SSet.{u}).Subcomplex).ι.app (op ⦋j⦌)) :=
  fun _ _ h => Subtype.ext h

open Limits SSet.modelCategoryQuillen in
theorem anod_mono {S T : SSet.{u}} (i : S ⟶ T) (hi : SSet.anodyneExtensions i) :
    ∀ j, Function.Injective (i.app (op ⦋j⦌)) := by
  classical
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hi
  have key : J.{u}.rlp (terminal.from Eo.{u}) := by
    intro A B i hi
    simp only [J, MorphismProperty.iSup_iff] at hi
    obtain ⟨n, ⟨k⟩⟩ := hi
    constructor
    intro f g sq
    obtain ⟨a0, ha⟩ := ext_co _ (horn_inj (n+1) k) (ofE f)
    refine ⟨⟨⟨toE _ a0, ?_, Subsingleton.elim _ _⟩⟩⟩
    apply ofE_ext
    have : ofE ((Λ[n+1, k]).ι ≫ toE _ a0) = pb (Λ[n+1, k]).ι (ofE (toE _ a0)) := rfl
    rw [this, ofE_toE, ha]
  have hl := hi _ key
  intro j σ τ hst
  let a : Co S := fun j' x => if h : j' = j then (if h ▸ x = σ then 1 else 0) else 0
  have sq : CommSq (toE S a) i (terminal.from Eo.{u}) (terminal.from T) := ⟨Subsingleton.elim _ _⟩
  have h1 : pb i (ofE sq.lift) = a := by
    have := congrArg ofE sq.fac_left
    rw [ofE_toE] at this; exact this
  have h2 := congrFun (congrFun h1 j) σ
  have h3 := congrFun (congrFun h1 j) τ
  have h4 : a j σ = a j τ := by rw [← h2, ← h3]; exact congrArg (ofE sq.lift j) hst
  by_contra hne
  have h5 : a j σ = 1 := by simp [a]
  have h6 : a j τ = 0 := by simp [a, Ne.symm hne]
  rw [h5, h6] at h4
  exact one_ne_zero h4

theorem lift_ac {S T : SSet.{u}} (i : S ⟶ T) (hm : ∀ j, Function.Injective (i.app (op ⦋j⦌)))
    (hac : ∀ z : Co T, pb i z = 0 → dl z = 0 → ∃ y : Co T, pb i y = 0 ∧ dl y = z) : HasLiftingProperty i dm.{u} := by
  classical
  constructor
  intro f g sq
  let a := ofE f
  let w := ofZ g
  have hw : dl w = 0 := dl_ofZ g
  have haw : dl a = pb i w := by
    have := congrArg ofZ sq.w
    rw [ofZ_dm] at this; exact this
  obtain ⟨a0, ha0⟩ := ext_co i hm a
  have pba : ∀ x y : Co T, pb i (x + y) = pb i x + pb i y := fun x y => rfl
  obtain ⟨y, hy1, hy2⟩ := hac (dl a0 + w) (by
      rw [pba, ← dl_pb, ha0, haw]; funext j σ; exact z2 _) (by rw [dl_add, dl_dl, hw, add_zero])
  refine ⟨⟨⟨toE T (a0 + y), ?_, ?_⟩⟩⟩
  · apply ofE_ext
    have : ofE (i ≫ toE T (a0+y)) = pb i (ofE (toE T (a0+y))) := rfl
    rw [this, ofE_toE, pba, ha0, hy1, add_zero]
  · apply ofZ_ext
    rw [ofZ_dm, ofE_toE, dl_add, hy2]
    funext j σ; simp only [Pi.add_apply]; linear_combination (dl a0 j σ) * two0

open HomotopicalAlgebra SSet.modelCategoryQuillen Simplicial in
theorem dm_fib : SSet.modelCategoryQuillen.J.{u}.rlp dm.{u} := by
  intro A B i hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine lift_ac _ (horn_inj _ _) ?_
  intro z h1 h2
  obtain ⟨y, hy1, hy2⟩ := horn_ac (n+1) k z (fun j σ hσ => congrFun (congrFun h1 j) ⟨σ, hσ⟩) h2
  exact ⟨y, by funext j σ; exact hy1 j σ.1 σ.2, hy2⟩

theorem anod_ac {S T : SSet.{u}} (i : S ⟶ T) (hi : SSet.anodyneExtensions i) (z : Co T) (h1 : pb i z = 0)
    (h2 : dl z = 0) : ∃ y : Co T, pb i y = 0 ∧ dl y = z := by
  rw [SSet.anodyneExtensions_eq_llp_rlp] at hi
  have := hi _ dm_fib
  have sq : CommSq (toE S 0) i dm (toZ T z h2) := ⟨by
    apply ofZ_ext
    rw [ofZ_dm, ofE_toE]
    have : ofZ (i ≫ toZ T z h2) = pb i (ofZ (toZ T z h2)) := rfl
    rw [this, ofZ_toZ, h1]; funext j σ; cases j <;> simp [dl]⟩
  refine ⟨ofE sq.lift, ?_, ?_⟩
  · have := congrArg ofE sq.fac_left
    rw [ofE_toE] at this; exact this
  · rw [← ofZ_dm, sq.fac_right, ofZ_toZ]

theorem anod_h {S T : SSet.{u}} (i : S ⟶ T) (hi : SSet.anodyneExtensions i) :
    ∃ h : Co T →ₗ[ZMod 2] Co T, ∀ z, pb i z = 0 → pb i (h z) = 0 ∧ dl (h z) + h (dl z) = z := by
  let R : Submodule (ZMod 2) (Co T) :=
    { carrier := {z | pb i z = 0}
      add_mem' := fun {x y} hx hy => by
        change pb i x + pb i y = 0
        rw [show pb i x = 0 from hx, show pb i y = 0 from hy, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c x hx => by
        change c • pb i x = 0
        rw [show pb i x = 0 from hx, smul_zero] }
  let d : Co T →ₗ[ZMod 2] Co T :=
    { toFun := dl
      map_add' := dl_add
      map_smul' := fun c x => by
        funext j σ; cases j <;> simp [dl, Finset.mul_sum] }
  exact exh _ d dl_dl R (fun x hx => by
    change pb i (dl x) = 0
    rw [← dl_pb, show pb i x = 0 from hx]; funext j σ; cases j <;> simp [dl])
    (fun x hx h => anod_ac i hi x hx h)
end anod
section A
variable {D : Type u} [Preorder D] (pt : PP → D)

def HH (Y : Dᵒᵖ ⥤ SSet.{u}) : Type u := {β : CC Y //
  (∀ p i (s : Ch D i), ¬ pt p ≤ s 0 → β p i s = 0) ∧ (∀ p i (s : Ch D i), pt p ≤ s 0 → dd β p i s = 0)}
def pc {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (β : CC Y) : CC X := fun p i s j σ => β p i s j (ap f σ)
theorem dd_pc {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (β : CC Y) : dd (pc f β) = pc f (dd β) := by
  funext p i s j σ
  have e1 : dS (pc f β) p i s j σ = dS β p i s j (ap f σ) := by
    cases i with
    | zero => rfl
    | succ i => exact Finset.sum_congr rfl fun a _ => congrArg (β p i _ j) (ap_rs f _ σ)
  have e2 : dF (pc f β) p i s j σ = dF β p i s j (ap f σ) := by
    cases j with
    | zero => rfl
    | succ j =>
      change (∑ b : Fin (j+2), β p i s j (ap f (sm _ (SimplexCategory.δ b) σ))) = ∑ b : Fin (j+2), β p i s j (sm _ (SimplexCategory.δ b) (ap f σ))
      exact Finset.sum_congr rfl fun a _ => congrArg (β p i _ j) (ap_sm f _ σ)
  simp only [dd, Pi.add_apply, pc] at e1 e2 ⊢
  rw [e1, e2]; rfl
def HM {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (β : HH pt Y) : HH pt X :=
  ⟨pc f β.1, fun p i s h => by funext j σ; exact congrFun (congrFun (β.2.1 p i s h) j) _,
    fun p i s h => by rw [dd_pc]; funext j σ; exact congrFun (congrFun (β.2.2 p i s h) j) _⟩

/-- representable times simplex -/
def RR (c : D) (n : SimplexCategory) : Dᵒᵖ ⥤ SSet.{u} where
  obj x := { obj := fun m => ULift.{u} {_θ : m.unop ⟶ n // x.unop ≤ c}
             map := fun f => ↾fun t => ⟨⟨f.unop ≫ t.down.1, t.down.2⟩⟩
             map_id := fun m => by ext t; simp
             map_comp := fun f g => by ext t; simp }
  map h := { app := fun m => ↾fun t => ⟨⟨t.down.1, (leOfHom h.unop).trans t.down.2⟩⟩
             naturality := fun _ _ _ => by ext t; rfl }
  map_id x := by ext m t; rfl
  map_comp f g := by ext m t; rfl
def rm {c c' : D} {n n' : SimplexCategory} (h : c ≤ c') (θ : n ⟶ n') : RR c n ⟶ RR c' n' where
  app x := { app := fun m => ↾fun t => ⟨⟨t.down.1 ≫ θ, t.down.2.trans h⟩⟩
             naturality := fun _ _ _ => by ext t; apply ULift.ext; apply Subtype.ext; exact Category.assoc _ _ _ }
  naturality _ _ _ := by ext m t; rfl

def AA : Dᵒᵖ ⥤ SSet.{u} where
  obj c := { obj := fun n => HH pt (RR c.unop n.unop)
             map := fun f => ↾fun β => HM pt (rm le_rfl f.unop) β
             map_id := fun n => by
               ext β; apply Subtype.ext; funext p i s j σ
               exact congrArg (β.1 p i s j) (ULift.ext _ _ (Subtype.ext (Category.comp_id _)))
             map_comp := fun f g => by
               ext β; apply Subtype.ext; funext p i s j σ
               exact congrArg (β.1 p i s j) (ULift.ext _ _ (Subtype.ext (Category.assoc _ _ _).symm)) }
  map h := { app := fun n => ↾fun β => HM pt (rm (leOfHom h.unop) (𝟙 _)) β
             naturality := fun m n f => by
               ext β; apply Subtype.ext; funext p i s j σ
               refine congrArg (β.1 p i s j) (ULift.ext _ _ (Subtype.ext ?_))
               first
                 | (change (σ.down.1 ≫ 𝟙 _) ≫ f.unop = (σ.down.1 ≫ f.unop) ≫ 𝟙 _; simp)
                 | (change (σ.down.1 ≫ f.unop) ≫ 𝟙 _ = (σ.down.1 ≫ 𝟙 _) ≫ f.unop; simp) }
  map_id c := by
    ext n β; apply Subtype.ext; funext p i s j σ
    exact congrArg (β.1 p i s j) (ULift.ext _ _ (Subtype.ext (Category.comp_id _)))
  map_comp f g := by
    ext n β; apply Subtype.ext; funext p i s j σ
    refine congrArg (β.1 p i s j) (ULift.ext _ _ (Subtype.ext ?_))
    change σ.down.1 ≫ 𝟙 _ = (σ.down.1 ≫ 𝟙 _) ≫ 𝟙 _
    simp

def ch (X : Dᵒᵖ ⥤ SSet.{u}) {x : D} {n : SimplexCategory} (σ : El X x n) : RR x n ⟶ X where
  app y := { app := fun m => ↾fun t => sm (X.obj y) (m := m.unop) t.down.1 (rs X (x := y.unop) t.down.2 σ)
             naturality := fun m m' f => by
               ext t
               exact (sm_sm (X.obj y) f.unop t.down.1 (m := m'.unop) (n := m.unop) _).symm }
  naturality y z h := by
    ext m t
    have e1 := rs_sm X (leOfHom h.unop) (m := m.unop) t.down.1 (rs X (x := y.unop) t.down.2 σ)
    rw [rs_rs] at e1
    exact e1.symm

def mk (X : Dᵒᵖ ⥤ SSet.{u}) (β : HH pt X) : X ⟶ AA pt where
  app x := { app := fun n => ↾fun σ => HM pt (ch X (x := x.unop) (n := n.unop) σ) β
             naturality := fun n m f => by
               ext σ; apply Subtype.ext; funext p i s j t
               refine congrArg (β.1 p i s j) ?_
               change sm _ t.down.1 (rs X _ (sm _ f.unop σ)) = sm _ (t.down.1 ≫ f.unop) (rs X _ σ)
               rw [rs_sm, sm_sm] }
  naturality x y h := by
    ext n σ; apply Subtype.ext; funext p i s j t
    refine congrArg (β.1 p i s j) ?_
    change sm _ t.down.1 (rs X _ (rs X (leOfHom h.unop) σ)) = sm _ (t.down.1 ≫ 𝟙 _) (rs X _ σ)
    rw [rs_rs, Category.comp_id]

def top (x : D) (n : SimplexCategory) : El (RR x n) x n := ⟨⟨𝟙 n, le_rfl⟩⟩
variable {pt}
def ev0 {X : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ AA pt) : CC X := fun p i s j σ => (ap f σ).1 p i s j (top _ _)
theorem ev_rs {X : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ AA pt) {x : D} {n : SimplexCategory} (σ : El X x n)
    (p : PP) (i : ℕ) (s : Ch D i) (h : lst s ≤ x) (j : ℕ) (θ : ⦋j⦌ ⟶ n) :
    ev0 f p i s j (sm _ θ (rs X h σ)) = (ap f σ).1 p i s j ⟨⟨θ, h⟩⟩ := by
  have e1 : ap f (sm _ θ (rs X h σ)) = sm _ θ (rs (AA pt) h (ap f σ)) := by rw [ap_sm, ap_rs]
  simp only [ev0, e1]
  refine congrArg ((ap f σ).1 p i s j) ?_
  apply ULift.ext; apply Subtype.ext
  change (𝟙 _ ≫ θ) ≫ 𝟙 _ = θ
  simp
def ev {X : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ AA pt) : HH pt X :=
  ⟨ev0 f, fun p i s h => by
      funext j σ; exact congrFun (congrFun ((ap f σ).2.1 p i s h) j) _,
   fun p i s h => by
      funext j σ
      refine Eq.trans ?_ (congrFun (congrFun ((ap f σ).2.2 p i s h) j) (top _ _))
      have e1 : dS (ev0 f) p i s j σ = dS (ap f σ).1 p i s j (top _ _) := by
        cases i with
        | zero => rfl
        | succ i =>
          refine Finset.sum_congr rfl fun a _ => ?_
          have := ev_rs f σ p i (fc s a) (fc_le s a) j (𝟙 _)
          rw [sm_id] at this; exact this
      have e2 : dF (ev0 f) p i s j σ = dF (ap f σ).1 p i s j (top _ _) := by
        cases j with
        | zero => rfl
        | succ j =>
          change (∑ b : Fin (j+2), ev0 f p i s j (sm _ (SimplexCategory.δ b) σ)) = ∑ b : Fin (j+2), (ap f σ).1 p i s j (sm _ (SimplexCategory.δ b) (top _ _))
          refine Finset.sum_congr rfl fun a _ => ?_
          have := ev_rs f σ p i s le_rfl j (SimplexCategory.δ a)
          rw [rs_rfl] at this; rw [this]
          refine congrArg ((ap f σ).1 p i s j) ?_
          apply ULift.ext; apply Subtype.ext
          exact (Category.comp_id _).symm
      simp only [dd, Pi.add_apply, e1, e2]; rfl⟩
theorem mk_ev {X : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ AA pt) : mk pt X (ev f) = f := by
  ext x n σ; apply Subtype.ext; funext p i s j t
  exact ev_rs f (x := x.unop) (n := n.unop) σ p i s t.down.2 j t.down.1
theorem comp_mk {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (β : HH pt Y) : f ≫ mk pt Y β = mk pt X (HM pt f β) := by
  ext x n σ; apply Subtype.ext; funext p i s j t
  refine congrArg (β.1 p i s j) ?_
  change sm _ t.down.1 (rs Y _ (ap f σ)) = ap f (sm _ t.down.1 (rs X _ σ))
  rw [ap_sm, ap_rs]
theorem ev_mk {X : Dᵒᵖ ⥤ SSet.{u}} (β : HH pt X) : ev (mk pt X β) = β := by
  apply Subtype.ext; funext p i s j σ
  refine congrArg (β.1 p i s j) ?_
  change sm _ (𝟙 _) (rs X _ σ) = σ
  rw [sm_id, rs_rfl]
theorem ev_comp {X Y : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ AA pt) : ev (f ≫ g) = HM pt f (ev g) := rfl
end A
section inj
variable {D : Type u} [Preorder D] {pt : PP → D}
theorem AA_inj (hpt : ∀ (n : ℕ) (b b' : Bool), pt (n+1, b') ≤ pt (n, b))
    (X Y : Dᵒᵖ ⥤ SSet.{u}) (i : X ⟶ Y) (hi : ∀ c, SSet.anodyneExtensions (i.app c)) (a : X ⟶ AA pt) :
    ∃ b : Y ⟶ AA pt, i ≫ b = a := by
  classical
  have hinj : ∀ (x : D) j, Function.Injective ((i.app (op x)).app (op ⦋j⦌)) := fun x => anod_mono _ (hi (op x))
  choose h hh using fun x : D => anod_h (i.app (op x)) (hi (op x))
  let α := ev a
  let β0 : CC Y := fun p k s => (ext_co (i.app (op (lst s))) (hinj _) (α.1 p k s)).choose
  have hβ0 : pc i β0 = α.1 := by
    funext p k s; exact (ext_co (i.app (op (lst s))) (hinj _) (α.1 p k s)).choose_spec
  let e := dd β0
  have hde : dd e = 0 := dd_dd _
  have he : ∀ p k (s : Ch D k), pt p ≤ s 0 → pb (i.app (op (lst s))) (e p k s) = 0 := by
    intro p k s hp
    have h1 : pc i e = dd α.1 := by rw [← hβ0, dd_pc]
    exact (congrFun (congrFun (congrFun h1 p) k) s).trans (α.2.2 p k s hp)
  let Γ : ∀ k : ℕ, ∀ (_ : PP) (s : Ch D k), Co (Y.obj (op (lst s))) := fun k => Nat.rec
    (motive := fun k => ∀ (_ : PP) (s : Ch D k), Co (Y.obj (op (lst s))))
    (fun p s => h (lst s) (e p 0 s))
    (fun k ih p s => h (lst s) (e p (k+1) s + fun j σ => ∑ a : Fin (k+2), ih p (fc s a) j (rs Y (fc_le s a) σ))) k
  let γ : CC Y := fun p k s => Γ k p s
  have hγ : ∀ p k (s : Ch D k), γ p k s = h (lst s) (e p k s + dS γ p k s) := by
    intro p k s
    cases k with
    | zero =>
      have : dS γ p 0 s = 0 := rfl
      rw [this, add_zero]; rfl
    | succ k => rfl
  have pba : ∀ {S T : SSet.{u}} (i : S ⟶ T) (x y : Co T), pb i (x + y) = pb i x + pb i y := fun _ x y => rfl
  have main : ∀ k p (s : Ch D k), pt p ≤ s 0 → pb (i.app (op (lst s))) (e p k s + dS γ p k s) = 0 ∧ dd γ p k s = e p k s := by
    intro k
    induction k with
    | zero =>
      intro p s hp
      have h0 : ∀ q, dS γ q 0 s = 0 := fun q => rfl
      have A1 : ∀ q, pt q ≤ s 0 → pb (i.app (op (lst s))) (e q 0 s + dS γ q 0 s) = 0 := by
        intro q hq; rw [h0, add_zero]; exact he q 0 s hq
      refine ⟨A1 p hp, ?_⟩
      have k1 := (hh (lst s) _ (A1 p hp)).2
      rw [← hγ] at k1
      have k2 : dl (e p 0 s + dS γ p 0 s) = (e (p.1+1, true) 0 s + dS γ (p.1+1, true) 0 s) + (e (p.1+1, false) 0 s + dS γ (p.1+1, false) 0 s) := by
        simp only [h0, add_zero]
        have := congrFun (congrFun (congrFun hde p) 0) s
        funext j σ
        have := congrFun (congrFun this j) σ
        simp only [dd, Pi.add_apply, dF, dE, Pi.zero_apply] at this ⊢
        have h5 : dS e p 0 s j σ = 0 := rfl
        rw [h5] at this
        linear_combination this - (e (p.1+1, true) 0 s j σ + e (p.1+1, false) 0 s j σ) * two0
      rw [k2, map_add, ← hγ, ← hγ] at k1
      simp only [dd, Pi.add_apply, dF, dE]
      funext j σ
      have k1 := congrFun (congrFun k1 j) σ
      have h7 : dS γ p 0 s j σ = 0 := rfl
      simp only [Pi.add_apply] at k1 ⊢
      rw [h7, add_zero] at k1; rw [h7, zero_add]; exact k1
    | succ k ih =>
      intro p s hp
      have A1 : ∀ q, pt q ≤ s 0 → pb (i.app (op (lst s))) (e q (k+1) s + dS γ q (k+1) s) = 0 := by
        intro q hq
        rw [pba, he q _ s hq, zero_add]
        funext j σ
        change (∑ a : Fin (k+2), γ q k (fc s a) j (rs Y (fc_le s a) ((i.app (op (lst s))).app (op ⦋j⦌) σ))) = 0
        refine Finset.sum_eq_zero fun a _ => ?_
        have h1 := ih q (fc s a) (hq.trans (fc_ge s a))
        have h2 := (hh _ _ h1.1).1
        rw [← hγ] at h2
        have h3 := congrFun (congrFun h2 j) (rs X (fc_le s a) σ)
        refine Eq.trans (congrArg (γ q k (fc s a) j) ?_) h3
        exact (ap_rs i (fc_le s a) σ).symm
      refine ⟨A1 p hp, ?_⟩
      have k1 := (hh (lst s) _ (A1 p hp)).2
      rw [← hγ] at k1
      have k2 : dl (e p (k+1) s + dS γ p (k+1) s) = (e (p.1+1, true) (k+1) s + dS γ (p.1+1, true) (k+1) s) + (e (p.1+1, false) (k+1) s + dS γ (p.1+1, false) (k+1) s) := by
        have r1 := congrFun (congrFun (congrFun hde p) (k+1)) s
        have r2 : dS (dd γ) p (k+1) s = dS e p (k+1) s := by
          funext j σ
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [(ih p (fc s a) (hp.trans (fc_ge s a))).2]
        have r3 : dS (dd γ) = dF (dS γ) + dE (dS γ) := by
          simp only [dd, dS_add, dS_dS, dF_dS, dE_dS, zero_add]
        rw [r3] at r2
        rw [dl_add]
        funext j σ
        have r1 := congrFun (congrFun r1 j) σ
        have r2 := congrFun (congrFun r2 j) σ
        simp only [dd, Pi.add_apply, dF, dE, Pi.zero_apply] at r1 r2 ⊢
        linear_combination r1 + r2 - (e (p.1+1, true) (k+1) s j σ + e (p.1+1, false) (k+1) s j σ + dS γ (p.1+1, true) (k+1) s j σ + dS γ (p.1+1, false) (k+1) s j σ ) * two0
      rw [k2, map_add, ← hγ, ← hγ] at k1
      simp only [dd, Pi.add_apply, dF, dE]
      funext j σ
      have k1 := congrFun (congrFun k1 j) σ
      simp only [Pi.add_apply] at k1 ⊢
      linear_combination k1 + (dS γ p (k+1) s j σ) * two0
  let β1 := β0 + γ
  have h1 : ∀ p k (s : Ch D k), pt p ≤ s 0 → dd β1 p k s = 0 := by
    intro p k s hp
    simp only [β1, dd_add, Pi.add_apply]
    rw [(main k p s hp).2]
    funext j σ; exact z2 _
  let β : CC Y := fun p k s => if pt p ≤ s 0 then β1 p k s else 0
  have hβ1 : ∀ p k (s : Ch D k), pt p ≤ s 0 → β p k s = β1 p k s := fun p k s hp => if_pos hp
  have hβ : (∀ p i (s : Ch D i), ¬ pt p ≤ s 0 → β p i s = 0) ∧ (∀ p i (s : Ch D i), pt p ≤ s 0 → dd β p i s = 0) := by
    refine ⟨fun p k s hp => if_neg hp, fun p k s hp => ?_⟩
    rw [EE.dd (pt := pt) hpt (x := lst s) (β := β) (γ := β1) (fun p k s hp _ => if_pos hp) p k s hp le_rfl]
    exact h1 p k s hp
  let B : HH pt Y := ⟨β, hβ⟩
  refine ⟨mk pt Y B, (comp_mk i B).trans ((congrArg (mk pt X) ?_).trans (mk_ev a))⟩
  apply Subtype.ext
  funext p k s
  by_cases hp : pt p ≤ s 0
  · change pb (i.app (op (lst s))) (β p k s) = α.1 p k s
    rw [hβ1 p k s hp]
    have h2 := (hh _ _ (main k p s hp).1).1
    rw [← hγ] at h2
    change pb _ (β0 p k s) + pb _ (γ p k s) = _
    rw [h2, add_zero]
    exact congrFun (congrFun (congrFun hβ0 p) k) s
  · rw [(ev a).2.1 p k s hp]
    change pb (i.app (op (lst s))) (β p k s) = 0
    rw [hβ.1 p k s hp]; rfl
end inj
section ord
def tab (x y : Fin 8) (d : ℕ) : Bool :=
  if 3 ≤ d then true else if d = 2 then !(y == 6 && x == 0) && !(y == 7 && x == 1)
  else if d = 1 then (if y.val < 2 then true else if y.val < 4 then x != 0 else if y.val < 6 then x != 1
    else if y = 6 then (x == 2 || x == 3 || x == 6 || x == 7) else decide (4 ≤ x.val))
  else (x == y || (decide (y.val < 2) && decide (2 ≤ x.val)) || (x == 6 && (y == 2 || y == 4)) || (x == 7 && (y == 3 || y == 5)))
theorem tab_big (x y : Fin 8) (d : ℕ) (h : 3 ≤ d) : tab x y d = true := by simp [tab, h]
theorem tab_min (x y : Fin 8) (d : ℕ) : tab x y d = tab x y (min d 3) := by
  by_cases h : 3 ≤ d
  · rw [tab_big _ _ _ h, min_eq_right h, tab_big _ _ _ le_rfl]
  · rw [min_eq_left (by omega)]
theorem tab_tr0 : ∀ (x y z : Fin 8) (d e : Fin 4), tab x y d = true → tab y z e = true →
    tab x z (min (d.val + e.val) 3) = true := by decide +kernel
theorem tab_tr (x y z : Fin 8) (d e : ℕ) (h1 : tab x y d = true) (h2 : tab y z e = true) : tab x z (d+e) = true := by
  rw [tab_min] at h1 h2 ⊢
  have := tab_tr0 x y z ⟨min d 3, by omega⟩ ⟨min e 3, by omega⟩ h1 h2
  simp only at this
  rwa [show min (d+e) 3 = min (min d 3 + min e 3) 3 by omega]

structure Ob : Type u where
  n : ℕ
  k : Fin 8
instance : Preorder Ob.{u} where
  le x y := y.n ≤ x.n ∧ tab x.k y.k (x.n - y.n) = true
  le_refl x := ⟨le_rfl, by simp [tab]⟩
  le_trans x y z h1 h2 := ⟨h2.1.trans h1.1, by
    have := tab_tr _ _ _ _ _ h1.2 h2.2
    have e : x.n - y.n + (y.n - z.n) = x.n - z.n := by have := h1.1; have := h2.1; omega
    rwa [e] at this⟩
theorem ole {x y : Ob.{u}} : x ≤ y ↔ y.n ≤ x.n ∧ tab x.k y.k (x.n - y.n) = true := Iff.rfl
def pt (p : PP) : Ob.{u} := ⟨p.1, if p.2 then 6 else 7⟩
theorem hpt (n : ℕ) (b b' : Bool) : pt.{u} (n+1, b') ≤ pt (n, b) := by
  refine ⟨Nat.le_succ _, ?_⟩
  have : (pt.{u} (n+1, b')).n - (pt.{u} (n, b)).n = 1 := by simp [pt]
  rw [this]; clear this; change tab (if b' then 6 else 7) (if b then 6 else 7) 1 = true; revert b b'; decide

/-- covers: kinds and level offsets of a b v -/
def cv (k : Fin 8) (t : Bool) : Fin 8 × Fin 8 × Fin 8 × ℕ :=
  if k.val < 2 then (if t then (2, 3, 1, 1) else (4, 5, 0, 1))
  else if k = 2 ∨ k = 4 then (6, 6, 6, 0) else if k = 3 ∨ k = 5 then (7, 7, 7, 0) else (k, k, k, 0)
def ca (c : Ob.{u}) (t : Bool) : Ob.{u} := ⟨c.n, (cv c.k t).1⟩
def cb (c : Ob.{u}) (t : Bool) : Ob.{u} := ⟨c.n, (cv c.k t).2.1⟩
def cc (c : Ob.{u}) (t : Bool) : Ob.{u} := ⟨c.n + (cv c.k t).2.2.2, (cv c.k t).2.2.1⟩
theorem ca_le (c : Ob.{u}) (t) : ca c t ≤ c := by
  obtain ⟨n, k⟩ := c
  refine ⟨le_rfl, ?_⟩
  change tab (cv k t).1 k (n - n) = true
  rw [Nat.sub_self]; revert k t; decide
theorem cb_le (c : Ob.{u}) (t) : cb c t ≤ c := by
  obtain ⟨n, k⟩ := c
  refine ⟨le_rfl, ?_⟩
  change tab (cv k t).2.1 k (n - n) = true
  rw [Nat.sub_self]; revert k t; decide
theorem cv_a (c : Ob.{u}) (t) : cc c t ≤ ca c t := by
  obtain ⟨n, k⟩ := c
  refine ⟨Nat.le_add_right _ _, ?_⟩
  change tab (cv k t).2.2.1 (cv k t).1 (n + (cv k t).2.2.2 - n) = true
  rw [Nat.add_sub_cancel_left]; revert k t; decide
theorem cv_b (c : Ob.{u}) (t) : cc c t ≤ cb c t := by
  obtain ⟨n, k⟩ := c
  refine ⟨Nat.le_add_right _ _, ?_⟩
  change tab (cv k t).2.2.1 (cv k t).2.1 (n + (cv k t).2.2.2 - n) = true
  rw [Nat.add_sub_cancel_left]; revert k t; decide
theorem cof : ∀ k t, (cv k t).2.2.2 ≤ 1 := by decide
theorem ci0 : ∀ (k : Fin 8) (t : Bool) (x : Fin 8) (d : Fin 5), tab x (cv k t).1 d = true → tab x (cv k t).2.1 d = true →
    (cv k t).2.2.2 ≤ d.val ∧ tab x (cv k t).2.2.1 (d.val - (cv k t).2.2.2) = true := by decide +kernel
theorem ci (c : Ob.{u}) (t) (x : Ob.{u}) (h1 : x ≤ ca c t) (h2 : x ≤ cb c t) : x ≤ cc c t := by
  obtain ⟨n, k⟩ := c; obtain ⟨m, y⟩ := x
  have h3 : n ≤ m := h1.1
  have h1 : tab y (cv k t).1 (m - n) = true := h1.2
  have h2 : tab y (cv k t).2.1 (m - n) = true := h2.2
  change n + (cv k t).2.2.2 ≤ m ∧ tab y (cv k t).2.2.1 (m - (n + (cv k t).2.2.2)) = true
  have h4 := cof k t
  by_cases h : 4 ≤ m - n
  · exact ⟨by omega, tab_big _ _ _ (by omega)⟩
  · have := ci0 k t y ⟨m - n, by omega⟩ h1 h2
    exact ⟨by have := this.1; simp only at this; omega, by rw [← Nat.sub_sub]; exact this.2⟩
theorem cP0 : ∀ (k : Fin 8) (t : Bool) (b : Bool) (d : Fin 4), tab (if b then 6 else 7) k d = true →
    tab (if b then 6 else 7) (cv k t).1 d = true ∨ tab (if b then 6 else 7) (cv k t).2.1 d = true := by decide +kernel
theorem cP (c : Ob.{u}) (t) (p : PP) (h : pt p ≤ c) : pt p ≤ ca c t ∨ pt p ≤ cb c t := by
  obtain ⟨n, k⟩ := c; obtain ⟨m, b⟩ := p
  have h1 : n ≤ m := h.1
  have h2 : tab (if b then 6 else 7) k (m - n) = true := h.2
  by_cases h3 : 3 ≤ m - n
  · left; exact ⟨h1, tab_big _ _ _ h3⟩
  · rcases cP0 k t b ⟨m - n, by omega⟩ h2 with h | h
    · left; exact ⟨h1, h⟩
    · right; exact ⟨h1, h⟩
theorem cr0 : ∀ (k : Fin 8) (t : Bool) (x : Fin 8) (d : Fin 3), tab x k d = true → ∃ t',
    (tab (cv x t').1 (cv k t).1 d = true ∨ tab (cv x t').1 (cv k t).2.1 d = true) ∧
    (tab (cv x t').2.1 (cv k t).1 d = true ∨ tab (cv x t').2.1 (cv k t).2.1 d = true) := by decide +kernel
theorem cr (c d : Ob.{u}) (h : d ≤ c) (t) : ∃ t', (ca d t' ≤ ca c t ∨ ca d t' ≤ cb c t) ∧ (cb d t' ≤ ca c t ∨ cb d t' ≤ cb c t) := by
  obtain ⟨n, k⟩ := c; obtain ⟨m, x⟩ := d
  have h1 : n ≤ m := h.1
  have h2 : tab x k (m - n) = true := h.2
  by_cases h3 : 3 ≤ m - n
  · exact ⟨true, Or.inl ⟨h1, tab_big _ _ _ h3⟩, Or.inl ⟨h1, tab_big _ _ _ h3⟩⟩
  · obtain ⟨t', h4, h5⟩ := cr0 k t x ⟨m - n, by omega⟩ h2
    exact ⟨t', h4.imp (fun h => ⟨h1, h⟩) (fun h => ⟨h1, h⟩), h5.imp (fun h => ⟨h1, h⟩) (fun h => ⟨h1, h⟩)⟩

/-- the top object -/
def w0 : Ob.{u} := ⟨0, 0⟩
def InS (x : Ob.{u}) : Prop := (x ≤ ca w0 true ∨ x ≤ cb w0 true) ∧ (x ≤ ca w0 false ∨ x ≤ cb w0 false)
def of (k : Fin 8) : ℕ := if 6 ≤ k.val then 0 else if 2 ≤ k.val then 1 else 2
def ty (k : Fin 8) : Bool := k == 1 || k == 2 || k == 3 || k == 6
theorem of_le : ∀ k, of k ≤ 2 := by decide
theorem S1' : ∀ (x : Fin 8) (d : Fin 3), (tab x 2 d = true ∨ tab x 3 d = true) → (tab x 4 d = true ∨ tab x 5 d = true) →
    of x ≤ d.val := by decide +kernel
theorem S1 (x : Ob.{u}) (h : InS x) : of x.k ≤ x.n := by
  by_cases h3 : 3 ≤ x.n
  · have := of_le x.k; omega
  · exact S1' x.k ⟨x.n, by omega⟩ (h.1.imp (fun h => h.2) (fun h => h.2)) (h.2.imp (fun h => h.2) (fun h => h.2))
/-- level of the retraction -/
def rh (x : Ob.{u}) : ℕ := x.n - of x.k
theorem S3' : ∀ (x y : Fin 8) (d : Fin 3), tab x y d = true → of x < d.val + of y ∨ (of x = d.val + of y ∧ ty x = ty y) := by
  decide +kernel
theorem S3 (x y : Ob.{u}) (h : x ≤ y) (hx : InS x) (hy : InS y) : rh y < rh x ∨ (rh y = rh x ∧ ty x.k = ty y.k) := by
  have h1 := S1 x hx; have h2 := S1 y hy; have h4 := h.1
  simp only [rh]
  by_cases h3 : 3 ≤ x.n - y.n
  · have := of_le x.k; left; omega
  · rcases S3' x.k y.k ⟨x.n - y.n, by omega⟩ h.2 with h | h
    · left; simp only at h; omega
    · right; simp only at h; exact ⟨by omega, h.2⟩
theorem S4 (p : PP) (x : Ob.{u}) (h : pt p ≤ x) (hp : InS (pt.{u} p)) (hx : InS x) : rh x < p.1 ∨ (rh x = p.1 ∧ ty x.k = p.2) := by
  have := S3 _ _ h hp hx
  have e1 : rh (pt.{u} p) = p.1 := by obtain ⟨n, b⟩ := p; cases b <;> simp [rh, pt, of]
  have e2 : ty (pt.{u} p).k = p.2 := by obtain ⟨n, b⟩ := p; cases b <;> rfl
  rw [e1, e2] at this
  exact this.imp id (fun h => ⟨h.1, h.2.symm⟩)
theorem InS_mono {x y : Ob.{u}} (h : x ≤ y) (hy : InS y) : InS x :=
  ⟨hy.1.imp h.trans h.trans, hy.2.imp h.trans h.trans⟩
end ord
section desc
open Limits
variable {D : Type u} [Preorder D] {pt : PP → D}

def Pr (F G : Dᵒᵖ ⥤ SSet.{u}) : Dᵒᵖ ⥤ SSet.{u} where
  obj x := { obj := fun n => (F.obj x).obj n × (G.obj x).obj n
             map := fun f => ↾fun z => ((F.obj x).map f z.1, (G.obj x).map f z.2)
             map_id := fun n => by ext z <;> simp
             map_comp := fun f g => by ext z <;> simp }
  map h := { app := fun n => ↾fun z => ((F.map h).app n z.1, (G.map h).app n z.2)
             naturality := fun m n f => by
               ext z
               · exact NatTrans.naturality_apply (F.map h) f z.1
               · exact NatTrans.naturality_apply (G.map h) f z.2 }
  map_id x := by ext n z <;> simp
  map_comp f g := by ext n z <;> simp
def Pf (F G : Dᵒᵖ ⥤ SSet.{u}) : Pr F G ⟶ F where
  app x := { app := fun n => ↾fun z => z.1, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl
def Ps (F G : Dᵒᵖ ⥤ SSet.{u}) : Pr F G ⟶ G where
  app x := { app := fun n => ↾fun z => z.2, naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl
def Pl {F G H : Dᵒᵖ ⥤ SSet.{u}} (f : H ⟶ F) (g : H ⟶ G) : H ⟶ Pr F G where
  app x := { app := fun n => ↾fun z => ((f.app x).app n z, (g.app x).app n z)
             naturality := fun m n h => by
               ext z
               refine Prod.ext ?_ ?_
               · exact NatTrans.naturality_apply (f.app x) h z
               · exact NatTrans.naturality_apply (g.app x) h z }
  naturality x y h := by
    ext n z
    exact Prod.ext (ap_rs f (leOfHom h.unop) (x := y.unop) (y := x.unop) (n := n.unop) z)
      (ap_rs g (leOfHom h.unop) (x := y.unop) (y := x.unop) (n := n.unop) z)
theorem ap_comp {X Y Z : Dᵒᵖ ⥤ SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) {x : D} {n} (σ : El X x n) :
    ap (f ≫ g) σ = ap g (ap f σ) := rfl
def mkp {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {n} (a : El F x n) (b : El G x n) : El (Pr F G) x n := (a, b)
noncomputable def pe {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {n} (a : El F x n) (b : El G x n) : El (F ⨯ G) x n :=
  ap (prod.lift (Pf F G) (Ps F G)) (mkp a b)
theorem pe1 {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {n} (a : El F x n) (b : El G x n) :
    ap (prod.fst : F ⨯ G ⟶ F) (pe a b) = a := by
  change ap (prod.lift (Pf F G) (Ps F G) ≫ prod.fst) (mkp a b) = a
  rw [prod.lift_fst]; rfl
theorem pe2 {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {n} (a : El F x n) (b : El G x n) :
    ap (prod.snd : F ⨯ G ⟶ G) (pe a b) = b := by
  change ap (prod.lift (Pf F G) (Ps F G) ≫ prod.snd) (mkp a b) = b
  rw [prod.lift_snd]; rfl
theorem pext {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {n} {z z' : El (F ⨯ G) x n}
    (h1 : ap (prod.fst : F ⨯ G ⟶ F) z = ap prod.fst z') (h2 : ap (prod.snd : F ⨯ G ⟶ G) z = ap prod.snd z') :
    z = z' := by
  have e : Pl (prod.fst : F ⨯ G ⟶ F) prod.snd ≫ prod.lift (Pf F G) (Ps F G) = 𝟙 _ := by
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, Category.id_comp]; rfl
    · rw [Category.assoc, prod.lift_snd, Category.id_comp]; rfl
  have e1 : ∀ z : El (F ⨯ G) x n, z = ap (prod.lift (Pf F G) (Ps F G)) (mkp (ap prod.fst z) (ap prod.snd z)) := by
    intro z
    have : ap (Pl (prod.fst : F ⨯ G ⟶ F) prod.snd ≫ prod.lift (Pf F G) (Ps F G)) z = ap (𝟙 _) z := by rw [e]
    exact this.symm
  rw [e1 z, e1 z', h1, h2]
theorem pe_eta {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {n} (z : El (F ⨯ G) x n) :
    pe (ap prod.fst z) (ap prod.snd z) = z := pext (pe1 _ _) (pe2 _ _)
theorem pe_rs {F G : Dᵒᵖ ⥤ SSet.{u}} {x y : D} {n} (h : x ≤ y) (a : El F y n) (b : El G y n) :
    rs (F ⨯ G) h (pe a b) = pe (rs F h a) (rs G h b) := by
  apply pext
  · rw [ap_rs, pe1, pe1]
  · rw [ap_rs, pe2, pe2]
theorem pe_sm {F G : Dᵒᵖ ⥤ SSet.{u}} {x : D} {m n} (θ : m ⟶ n) (a : El F x n) (b : El G x n) :
    sm ((F ⨯ G).obj (op x)) θ (pe a b) = pe (sm _ θ a) (sm _ θ b) := by
  apply pext
  · rw [ap_sm, pe1, pe1]
  · rw [ap_sm, pe2, pe2]
theorem pe_map {F G F' G' : Dᵒᵖ ⥤ SSet.{u}} (f : F ⟶ F') (g : G ⟶ G') {x : D} {n} (a : El F x n) (b : El G x n) :
    ap (Limits.prod.map f g) (pe a b) = pe (ap f a) (ap g b) := by
  apply pext
  · rw [← ap_comp, prod.map_fst, ap_comp, pe1, pe1]
  · rw [← ap_comp, prod.map_snd, ap_comp, pe2, pe2]

theorem dd_tr {Z : Dᵒᵖ ⥤ SSet.{u}} {L L' : SSet.{u}} (φ : L' ⟶ L) (Q : D → Prop) (hQ : ∀ x y, x ≤ y → Q y → Q x)
    (em : ∀ x, Q x → ∀ n, L'.obj (op n) → El Z x n)
    (hrs : ∀ x y (h : x ≤ y) (q : Q y) n ℓ, rs Z h (em y q n ℓ) = em x (hQ x y h q) n ℓ)
    (hsm : ∀ x (q : Q x) m n (θ : m ⟶ n) ℓ, sm _ θ (em x q n ℓ) = em x q m (sm L' θ ℓ))
    (β0 : CC (kP (D := D) L)) (βz : CC Z)
    (H : ∀ p i (s : Ch D i) (q : Q (lst s)) j (ℓ : L'.obj (op ⦋j⦌)), β0 p i s j (φ.app _ ℓ) = βz p i s j (em _ q _ ℓ))
    (p i) (s : Ch D i) (q : Q (lst s)) (j) (ℓ : L'.obj (op ⦋j⦌)) :
    dd β0 p i s j (φ.app _ ℓ) = dd βz p i s j (em _ q _ ℓ) := by
  have e1 : dS β0 p i s j (φ.app _ ℓ) = dS βz p i s j (em _ q _ ℓ) := by
    cases i with
    | zero => rfl
    | succ i =>
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hrs]
      exact H p i (fc s a) (hQ _ _ (fc_le s a) q) j ℓ
  have e2 : dF β0 p i s j (φ.app _ ℓ) = dF βz p i s j (em _ q _ ℓ) := by
    cases j with
    | zero => rfl
    | succ j =>
      change (∑ b : Fin (j+2), β0 p i s j (sm L (SimplexCategory.δ b) (φ.app _ ℓ))) =
        ∑ b : Fin (j+2), βz p i s j (sm _ (SimplexCategory.δ b) (em _ q _ ℓ))
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hsm, ← H]
      exact congrArg (β0 p i s j) (NatTrans.naturality_apply φ (SimplexCategory.δ b).op ℓ).symm
  simp only [dd, Pi.add_apply, e1, e2, dE, H _ _ _ q]

/-- a raw cochain on the constant part gives an element for the product -/
theorem mkC (hpt : ∀ (n : ℕ) (b b' : Bool), pt (n+1, b') ≤ pt (n, b)) {F : Dᵒᵖ ⥤ SSet.{u}} {L : SSet.{u}}
    (β1 : CC (kP (D := D) L))
    (h : ∀ p i (s : Ch D i), pt p ≤ s 0 → ∀ j, El F (lst s) ⦋j⦌ → dd β1 p i s j = 0) :
    ∃ B : HH pt (F ⨯ kP L), ∀ p i (s : Ch D i) j z, pt p ≤ s 0 → B.1 p i s j z = β1 p i s j (ap prod.snd z) := by
  classical
  let β2 : CC (F ⨯ kP L) := pc prod.snd β1
  let β : CC (F ⨯ kP L) := fun p i s => if pt p ≤ s 0 then β2 p i s else 0
  refine ⟨⟨β, fun p k s hp => if_neg hp, fun p k s hp => ?_⟩, fun p i s j z hp => ?_⟩
  · rw [EE.dd (pt := pt) hpt (x := lst s) (β := β) (γ := β2) (fun p k s hp _ => if_pos hp) p k s hp le_rfl]
    rw [dd_pc]; funext j z
    exact congrFun (h p k s hp j (ap prod.fst z)) _
  · change β p i s j z = _
    simp only [β, if_pos hp]; rfl

abbrev yc (c : D) : Dᵒᵖ ⥤ SSet.{u} := yoneda.obj c ⋙ Functor.const SimplexCategoryᵒᵖ
abbrev uc {c : D} (U : Sieve c) : Dᵒᵖ ⥤ SSet.{u} := U.functor ⋙ Functor.const SimplexCategoryᵒᵖ
abbrev iu {c : D} (U : Sieve c) : uc U ⟶ yc c := Functor.whiskerRight U.functorInclusion (Functor.const SimplexCategoryᵒᵖ)
def ye {x c : D} (h : x ≤ c) (n : SimplexCategory) : El (yc c) x n := homOfLE h
def ue {x c : D} (U : Sieve c) (h : x ≤ c) (hu : U (homOfLE h)) (n : SimplexCategory) : El (uc U) x n := ⟨homOfLE h, hu⟩
theorem yel {x c : D} {n} (z : El (yc c) x n) : x ≤ c := leOfHom (show x ⟶ c from z)
theorem uel {x c : D} {U : Sieve c} {n} (z : El (uc U) x n) : ∃ h : x ≤ c, U (homOfLE h) := by
  let z' : {g : x ⟶ c // U g} := z
  exact ⟨leOfHom z'.1, z'.2⟩
theorem ysub {x c : D} {n} (z z' : El (yc c) x n) : z = z' := Subsingleton.elim (show x ⟶ c from z) z'
theorem usub {x c : D} {U : Sieve c} {n} (z z' : El (uc U) x n) : z = z' := by
  have : (show {g : x ⟶ c // U g} from z) = z' := Subtype.ext (Subsingleton.elim _ _)
  exact this

theorem desc (hpt : ∀ (n : ℕ) (b b' : Bool), pt (n+1, b') ≤ pt (n, b)) {c : D} (U : Sieve c) {a b v : D}
    (hac : a ≤ c) (hbc : b ≤ c) (hva : v ≤ a) (hvb : v ≤ b)
    (hi : ∀ x, x ≤ a → x ≤ b → x ≤ v) (hP : ∀ p, pt p ≤ c → pt p ≤ a ∨ pt p ≤ b)
    (hU : ∀ x (h : x ≤ c), U (homOfLE h) ↔ (x ≤ a ∨ x ≤ b)) :
    OMA.S_mo_515360_c2.Descent (AA pt) U := by
  classical
  intro K L j hj f g hfg
  let βa := (ev f).1
  let βb := (ev g).1
  have hjm : ∀ n, Mono (j.app n) := fun n => inferInstance
  have hji : ∀ n, Function.Injective (j.app n) := fun n => (mono_iff_injective _).mp (hjm n)
  let β0 : CC (kP (D := D) L) := fun p i s m ℓ =>
    if hl : lst s ≤ c then
      (if hk : ∃ k, j.app _ k = ℓ then βa p i s m (pe (ye hl _) hk.choose)
       else if hu : U (homOfLE hl) then βb p i s m (pe (ue U hl hu _) ℓ) else 0)
    else 0
  have FK : ∀ p i (s : Ch D i) (hl : lst s ≤ c) m (k : K.obj (op ⦋m⦌)), β0 p i s m (j.app _ k) = βa p i s m (pe (ye hl _) k) := by
    intro p i s hl m k
    have hk : ∃ k', j.app (op ⦋m⦌) k' = j.app _ k := ⟨k, rfl⟩
    have : hk.choose = k := hji _ hk.choose_spec
    simp only [β0, dif_pos hl, dif_pos hk, this]
  have cmp : ∀ p i (s : Ch D i) (hl : lst s ≤ c) (hu : U (homOfLE hl)) m (k : K.obj (op ⦋m⦌)),
      βa p i s m (pe (ye hl _) k) = βb p i s m (pe (ue U hl hu _) (j.app _ k)) := by
    intro p i s hl hu m k
    have h1 := congrArg (fun q => (ev q).1 p i s m (pe (ue U hl hu _) k)) hfg
    simp only [ev_comp] at h1
    change βa p i s m (ap _ _) = βb p i s m (ap _ _) at h1
    rw [pe_map, pe_map] at h1
    exact h1
  have FU : ∀ p i (s : Ch D i) (hl : ∃ h : lst s ≤ c, U (homOfLE h)) m (ℓ : L.obj (op ⦋m⦌)),
      β0 p i s m ℓ = βb p i s m (pe (ue U hl.choose hl.choose_spec _) ℓ) := by
    intro p i s hl m ℓ
    obtain ⟨h1, h2⟩ := hl
    by_cases hk : ∃ k, j.app _ k = ℓ
    · obtain ⟨k, rfl⟩ := hk
      rw [FK p i s h1, cmp p i s h1 h2]
    · simp only [β0, dif_pos h1, dif_neg hk, dif_pos h2]
  have DK : ∀ p i (s : Ch D i) (hl : lst s ≤ c) m (k : K.obj (op ⦋m⦌)), pt p ≤ s 0 → dd β0 p i s m (j.app _ k) = 0 := by
    intro p i s hl m k hp
    rw [dd_tr (Z := yc c ⨯ kP K) j (fun x => x ≤ c) (fun x y h h' => h.trans h') (fun x q n ℓ => pe (ye q n) ℓ)
      (fun x y h q n ℓ => by rw [pe_rs]; congr 1) (fun x q m n θ ℓ => by rw [pe_sm]; congr 1) β0 βa
      (fun p i s q j ℓ => FK p i s q j ℓ) p i s hl m k]
    exact congrFun (congrFun ((ev f).2.2 p i s hp) m) _
  have DU : ∀ p i (s : Ch D i) (hl : ∃ h : lst s ≤ c, U (homOfLE h)) m (ℓ : L.obj (op ⦋m⦌)), pt p ≤ s 0 → dd β0 p i s m ℓ = 0 := by
    intro p i s hl m ℓ hp
    have := dd_tr (Z := uc U ⨯ kP L) (𝟙 L) (fun x => ∃ h : x ≤ c, U (homOfLE h))
      (fun x y h h' => ⟨h.trans h'.choose, U.downward_closed h'.choose_spec (homOfLE h)⟩)
      (fun x q n ℓ => pe (ue U q.choose q.choose_spec n) ℓ)
      (fun x y h q n ℓ => by rw [pe_rs]; congr 1) (fun x q m n θ ℓ => by rw [pe_sm]; congr 1) β0 βb
      (fun p i s q j ℓ => FU p i s q j ℓ) p i s hl m ℓ
    exact this.trans (congrFun (congrFun ((ev g).2.2 p i s hp) m) _)
  let e : CC (kP (D := D) L) := fun p i s => if pt p ≤ s 0 ∧ lst s ≤ c then dd β0 p i s else 0
  have he0 : EE pt c e (dd β0) := fun p i s h1 h2 => if_pos ⟨h1, h2⟩
  have inU : ∀ x, (x ≤ a ∨ x ≤ b) → ∃ h : x ≤ c, U (homOfLE h) := fun x hx =>
    have hc : x ≤ c := hx.elim (fun h => h.trans hac) (fun h => h.trans hbc)
    ⟨hc, (hU x hc).mpr hx⟩
  obtain ⟨γ, g1, g2, g3, g4⟩ := lemR hpt (fun m ℓ => ∃ k, j.app (op ⦋m⦌) k = ℓ)
    (fun m ℓ b hk => by
      obtain ⟨k, rfl⟩ := hk
      exact ⟨sm K (SimplexCategory.δ b) k, NatTrans.naturality_apply j (SimplexCategory.δ b).op k⟩)
    hac hbc hva hvb hi hP e ((EE.dd hpt he0).trans (EE.of_eq (dd_dd _)))
    (fun p i s h1 h2 => (he0 p i s h1 (h2.trans hac)).trans
      (by funext m ℓ; exact DU p i s (inU _ (Or.inl h2)) m ℓ h1))
    (fun p i s h1 h2 => (he0 p i s h1 (h2.trans hbc)).trans
      (by funext m ℓ; exact DU p i s (inU _ (Or.inr h2)) m ℓ h1))
    (fun p i s m ℓ hk => by
      obtain ⟨k, rfl⟩ := hk
      simp only [e]; split_ifs with h
      · exact DK p i s h.2 m k h.1
      · rfl)
  obtain ⟨B, hB⟩ := mkC hpt (F := yc c) (β0 + γ) (fun p i s hp m z => by
    rw [dd_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, g1 p i s hp (yel z), he0 p i s hp (yel z)]
    funext ℓ; exact z2 _)
  refine ⟨mk pt _ B, ?_, ?_⟩
  · refine (comp_mk _ B).trans ((congrArg (mk pt _) ?_).trans (mk_ev f))
    apply Subtype.ext; funext p i s m z
    by_cases hp : pt p ≤ s 0
    · change B.1 p i s m (ap _ z) = βa p i s m z
      have hl : lst s ≤ c := yel (ap prod.fst z)
      have e1 : z = pe (ye hl _) (ap prod.snd z) := by
        conv_lhs => rw [← pe_eta z]
        congr 1
      rw [hB _ _ _ _ _ hp, e1, pe_map, pe2]
      change β0 p i s m (j.app _ _) + γ p i s m (j.app _ _) = _
      rw [FK p i s hl, g4 _ _ _ _ _ ⟨_, rfl⟩, add_zero]
    · rw [(ev f).2.1 p i s hp, (HM pt _ B).2.1 p i s hp]
  · refine (comp_mk _ B).trans ((congrArg (mk pt _) ?_).trans (mk_ev g))
    apply Subtype.ext; funext p i s m z
    by_cases hp : pt p ≤ s 0
    · change B.1 p i s m (ap _ z) = βb p i s m z
      have hl := uel (ap prod.fst z)
      have e1 : z = pe (ue U hl.choose hl.choose_spec _) (ap prod.snd z) := by
        conv_lhs => rw [← pe_eta z]
        congr 1
      rw [hB _ _ _ _ _ hp, e1, pe_map, pe2]
      change β0 p i s m _ + γ p i s m _ = _
      have hγ : γ p i s = 0 := by
        rcases (hU _ hl.choose).mp hl.choose_spec with h | h
        · exact g2 p i s hp h
        · exact g3 p i s hp h
      rw [FU p i s hl, hγ]
      exact add_zero _
    · rw [(ev g).2.1 p i s hp, (HM pt _ B).2.1 p i s hp]
end desc
section nd
open Limits
abbrev O := Ob.{u}
def bS (g : ∀ i, Ch O.{u} i → ZMod 2) : ∀ i, Ch O.{u} i → ZMod 2 := fun i => match i with
  | 0 => fun _ => 0
  | i+1 => fun s => ∑ a : Fin (i+2), g i (fc s a)
theorem bS_bS (g : ∀ i, Ch O.{u} i → ZMod 2) (i) (s : Ch O.{u} i) : bS (bS g) i s = 0 := by
  match i with
  | 0 => rfl
  | 1 => simp [bS]
  | i+2 =>
    refine dbl i (fun a b => g i (fc (fc s a) b)) ?_
    intro a b; simp only [fc_fc s a b]
def sg (n i : ℕ) : ZMod 2 := if n = 0 ∧ i = 0 then 1 else 0
def gn (n : ℕ) : ∀ i, Ch O.{u} i → ZMod 2 := match n with
  | 0 => fun _ _ => 0
  | n+1 => fun i s => if rh (s 0) = n ∧ ty (s 0).k = true then bS (gn n) i s + sg n i else 0
theorem gn_s (n i) (s : Ch O.{u} i) : gn (n+1) i s = if rh (s 0) = n ∧ ty (s 0).k = true then bS (gn n) i s + sg n i else 0 := rfl

theorem C1 : ∀ n i (s : Ch O.{u} i), InS (lst s) → rh (s 0) < n → bS (gn n) i s = 0 := by
  intro n
  induction n with
  | zero => intro i s _ h; omega
  | succ m IH =>
    intro i s hs h
    cases i with
    | zero => rfl
    | succ i =>
      have face : ∀ a : Fin (i+2), InS (lst (fc s a)) := fun a => InS_mono (fc_le s a) hs
      have hz : InS (s 0) := InS_mono (s.monotone (Fin.zero_le _)) hs
      have hfz : ∀ a : Fin (i+2), rh (fc s a 0) < rh (s 0) ∨ (rh (fc s a 0) = rh (s 0) ∧ ty (s 0).k = ty (fc s a 0).k) :=
        fun a => S3 _ _ (fc_ge s a) hz (InS_mono ((fc s a).monotone (Fin.zero_le _)) (face a))
      by_cases hc : rh (s 0) = m ∧ ty (s 0).k = true
      · have key : ∀ a : Fin (i+2), gn (m+1) i (fc s a) = bS (gn m) i (fc s a) + sg m i := by
          intro a
          rw [gn_s]
          split_ifs with h1
          · rfl
          · have h2 : rh (fc s a 0) < m := by
              rcases hfz a with h3 | h3
              · omega
              · exact absurd ⟨h3.1.trans hc.1, h3.2 ▸ hc.2⟩ h1
            rw [IH i (fc s a) (face a) h2]
            have : ¬ (m = 0 ∧ i = 0) := by omega
            simp [sg, this]
        change (∑ a : Fin (i+2), gn (m+1) i (fc s a)) = 0
        simp only [key, Finset.sum_add_distrib]
        have e1 : (∑ a : Fin (i+2), bS (gn m) i (fc s a)) = 0 := bS_bS (gn m) (i+1) s
        rw [e1, zero_add]
        by_cases hi : i = 0
        · subst hi; rw [Fin.sum_univ_two]; exact z2 _
        · simp [sg, hi]
      · refine Finset.sum_eq_zero fun a _ => ?_
        rw [gn_s, if_neg]
        intro h1
        rcases hfz a with h3 | h3
        · omega
        · exact hc ⟨h3.1.symm.trans h1.1, h3.2.trans h1.2⟩

abbrev Pt : SSet.{u} := (Functor.const _).obj PUnit
abbrev Em : SSet.{u} := (Functor.const _).obj PEmpty
abbrev kC := CC (kP (D := O.{u}) Pt.{u})
def σσ : Ph Pt.{u} := fun p j _ => if p = (0, true) ∧ j = 0 then 1 else 0
def gg : kC.{u} := fun p i s j _ => if p.2 = true ∧ j = 0 then gn p.1 i s else 0
theorem dP_σ : dP Pt.{u} σσ = 0 := by
  funext p j ℓ
  have h1 : ∀ b, σσ.{u} (p.1+1, b) j ℓ = 0 := fun b => if_neg (by simp)
  have h2 : dl (σσ.{u} p) j ℓ = 0 := by
    match j with
    | 0 => rfl
    | 1 =>
      change (∑ b : Fin 2, σσ.{u} p 0 _) = 0
      rw [Fin.sum_univ_two]; exact z2 _
    | j+2 => exact Finset.sum_eq_zero fun b _ => if_neg (by simp)
  simp only [dP, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]
theorem dgg (p : PP) (i) (s : Ch O.{u} i) (hp : pt p ≤ s 0) (hs : InS (lst s)) (j : ℕ) (ℓ : Pt.{u}.obj (op ⦋j⦌)) :
    (show kC.{u} from io (D := O.{u}) Pt.{u} σσ.{u} + dd gg.{u}) p i s j ℓ = 0 := by
  have hz : InS (s 0) := InS_mono (s.monotone (Fin.zero_le _)) hs
  change (io (D := O.{u}) Pt.{u} σσ.{u} + dd gg.{u}) p i s j ℓ = 0
  have h4 := S4 p (s 0) hp (InS_mono hp hz) hz
  obtain ⟨n, b⟩ := p
  have e1 : dS gg.{u} (n, b) i s j ℓ = if b = true ∧ j = 0 then bS (gn n) i s else 0 := by
    cases i with
    | zero => simp [dS, bS]
    | succ i =>
      change (∑ a : Fin (i+2), if b = true ∧ j = 0 then gn n i (fc s a) else 0) = _
      split_ifs
      · rfl
      · simp
  have e2 : dF gg.{u} (n, b) i s j ℓ = 0 := by
    match j with
    | 0 => rfl
    | 1 =>
      change (∑ c : Fin 2, gg.{u} (n, b) i s 0 _) = 0
      rw [Fin.sum_univ_two]; exact z2 _
    | j+2 =>
      change (∑ c : Fin (j+3), gg.{u} (n, b) i s (j+1) _) = 0
      exact Finset.sum_eq_zero fun c _ => if_neg (by simp)
  have e3 : dE gg.{u} (n, b) i s j ℓ = if j = 0 then gn (n+1) i s else 0 := by
    simp [dE, gg]
  have e4 : io Pt.{u} σσ (n, b) i s j ℓ = if j = 0 ∧ b = true then sg n i else 0 := by
    simp only [io, σσ, sg, Prod.mk.injEq]
    split_ifs <;> first | rfl | (exfalso; tauto)
  simp only [dd, Pi.add_apply, e1, e2, e3, e4]
  by_cases hj : j = 0
  · simp only [hj, and_true, true_and, if_true, add_zero]
    rw [gn_s]
    cases b with
    | true =>
      simp only [if_true]
      rcases h4 with h4 | h4
      · simp only at h4
        rw [C1 n i s hs h4, if_neg (by omega)]
        have : ¬ (n = 0 ∧ i = 0) := by omega
        simp [sg, this]
      · simp only at h4
        rw [if_pos h4]
        linear_combination (sg n i + bS (gn n) i s) * two0
    | false =>
      have hn : ¬ (rh (s 0) = n ∧ ty (s 0).k = true) := by
        simp only at h4
        rintro ⟨h5, h6⟩
        rcases h4 with h4 | h4
        · omega
        · rw [h6] at h4; exact absurd h4.2 (by simp)
      rw [if_neg hn]; simp
  · simp [hj]

def VV : Sieve w0.{u} where
  arrows x _ := (x ≤ ca w0 true ∨ x ≤ cb w0 true) ∨ (x ≤ ca w0 false ∨ x ≤ cb w0 false)
  downward_closed h g := h.imp (fun h => h.imp (leOfHom g).trans (leOfHom g).trans) (fun h => h.imp (leOfHom g).trans (leOfHom g).trans)
def jj : Em.{u} ⟶ Pt.{u} := (Functor.const _).map (↾PEmpty.elim)
theorem jm : Mono jj.{u} := ⟨fun g h _ => by ext n x; exact (show PEmpty from g.app n x).elim⟩
theorem dd0 {Y : O.{u}ᵒᵖ ⥤ SSet.{u}} : dd (0 : CC Y) = 0 := by
  have := dd_add (0 : CC Y) 0
  rw [add_zero, cself] at this; exact this

theorem nd : ¬ OMA.S_mo_515360_c2.Descent (AA pt) VV.{u} := by
  classical
  intro H
  let U1 : O.{u} → Prop := fun x => x ≤ ca w0 true ∨ x ≤ cb w0 true
  let U2 : O.{u} → Prop := fun x => x ≤ ca w0 false ∨ x ≤ cb w0 false
  let G : kC.{u} := fun p i s => if InS (lst s) then gg p i s else 0
  let T : kC.{u} := io Pt σσ + dd G
  let α : kC.{u} := fun p i s => if U1 (lst s) then T p i s else 0
  have ddT : dd T = 0 := by
    simp only [T, dd_add, dd_io, dP_σ, dd_dd, add_zero]
    funext p i s j ℓ; simp [io]
  have T0 : ∀ p i (s : Ch O.{u} i), pt p ≤ s 0 → InS (lst s) → T p i s = 0 := by
    intro p i s hp hs
    have : EE pt (lst s) T (io Pt σσ + dd gg) :=
      (EE.of_eq rfl).add (EE.dd hpt fun p i t h1 h2 => if_pos (InS_mono h2 hs))
    rw [this p i s hp le_rfl]
    funext j ℓ; exact dgg p i s hp hs j ℓ
  have α1 : ∀ x, U1 x → EE pt x α T := fun x hx p i s h1 h2 => if_pos (hx.imp h2.trans h2.trans)
  have α2 : ∀ x, U2 x → EE pt x α 0 := fun x hx p i s h1 h2 => by
    by_cases h : U1 (lst s)
    · simp only [α, if_pos h]; exact T0 p i s h1 ⟨h, hx.imp h2.trans h2.trans⟩
    · simp only [α, if_neg h]; rfl
  obtain ⟨B, hB⟩ := mkC hpt (F := uc VV.{u}) α (fun p i s hp m z => by
    obtain ⟨hl, hu⟩ := uel z
    rcases hu with hu | hu
    · rw [EE.dd hpt (α1 _ hu) p i s hp le_rfl, ddT]; rfl
    · rw [EE.dd hpt (α2 _ hu) p i s hp le_rfl, dd0]; rfl)
  let Z : HH pt (yc w0.{u} ⨯ kP Em.{u}) := ⟨0, fun _ _ _ _ => rfl, fun _ _ _ _ => by rw [dd0]; rfl⟩
  obtain ⟨d, _, hd⟩ := H Em.{u} Pt.{u} jj jm (mk pt _ Z) (mk pt _ B) (by
    ext x n z
    exact (show PEmpty from ap (x := x.unop) (n := n.unop) (prod.snd : uc VV.{u} ⨯ kP Em.{u} ⟶ kP Em) z).elim)
  let δ : kC.{u} := fun p i s j ℓ => if hl : lst s ≤ w0 then (ev d).1 p i s j (pe (ye hl _) ℓ) else 0
  have dδ : EE pt w0 (dd δ) 0 := by
    intro p i s hp hl
    funext j ℓ
    have := dd_tr (Z := yc w0.{u} ⨯ kP Pt.{u}) (𝟙 Pt) (fun x => x ≤ w0) (fun x y h h' => h.trans h')
      (fun x q n ℓ => pe (ye q n) ℓ)
      (fun x y h q n ℓ => by rw [pe_rs]; congr 1) (fun x q m n θ ℓ => by rw [pe_sm]; congr 1) δ (ev d).1
      (fun p i s q j ℓ => dif_pos q) p i s hl j ℓ
    exact this.trans (congrFun (congrFun ((ev d).2.2 p i s hp) j) _)
  have δα : ∀ x (hx : x ≤ w0) (hV : VV (homOfLE hx)), EE pt x δ α := by
    intro x hx hV p i s h1 h2
    funext j ℓ
    have hl : lst s ≤ w0 := h2.trans hx
    have hu : VV (homOfLE hl) := VV.downward_closed hV (homOfLE h2)
    have h3 := congrArg (fun q => (ev q).1 p i s j (pe (ue VV hl hu _) ℓ)) hd
    simp only [ev_comp, ev_mk] at h3
    rw [hB _ _ _ _ _ h1, pe2] at h3
    change (ev d).1 p i s j (ap _ _) = _ at h3
    rw [pe_map] at h3
    simp only [δ, dif_pos hl]
    exact h3
  obtain ⟨γ1, g1, _, _, _⟩ := lemR hpt (fun _ _ => False) (fun _ _ _ h => h) (ca_le w0 false) (cb_le w0 false)
    (cv_a w0 false) (cv_b w0 false) (ci w0 false) (cP w0 false) δ dδ
    ((δα _ (ca_le w0 false) (Or.inr (Or.inl le_rfl))).trans (α2 _ (Or.inl le_rfl)))
    ((δα _ (cb_le w0 false) (Or.inr (Or.inr le_rfl))).trans (α2 _ (Or.inr le_rfl)))
    (fun _ _ _ _ _ h => h.elim)
  obtain ⟨γ2, g2, _, _, _⟩ := lemR hpt (fun _ _ => False) (fun _ _ _ h => h) (ca_le w0 true) (cb_le w0 true)
    (cv_a w0 true) (cv_b w0 true) (ci w0 true) (cP w0 true) (δ + T)
    (by rw [dd_add, ddT, add_zero]; exact dδ)
    ((((δα _ (ca_le w0 true) (Or.inl (Or.inl le_rfl))).trans (α1 _ (Or.inl le_rfl))).add (EE.of_eq rfl)).trans (EE.of_eq (cself T)))
    ((((δα _ (cb_le w0 true) (Or.inl (Or.inr le_rfl))).trans (α1 _ (Or.inr le_rfl))).add (EE.of_eq rfl)).trans (EE.of_eq (cself T)))
    (fun _ _ _ _ _ h => h.elim)
  have fin : EE pt w0 (dd (γ1 + γ2 + G)) (io Pt σσ) := by
    intro p i s h1 h2
    have e1 := g1 p i s h1 h2
    have e2 := g2 p i s h1 h2
    funext j ℓ
    simp only [dd_add, Pi.add_apply, e1, e2, T]
    linear_combination (δ p i s j ℓ + dd G p i s j ℓ) * two0
  have ev1 : ∀ (β : kC.{u}) b, dd β (0, b) 0 (cst w0) 0 PUnit.unit
      = β (1, true) 0 (cst w0) 0 PUnit.unit + β (1, false) 0 (cst w0) 0 PUnit.unit := by
    intro β b
    have h1 : dS β (0, b) 0 (cst w0) 0 PUnit.unit = 0 := rfl
    have h2 : dF β (0, b) 0 (cst w0) 0 PUnit.unit = 0 := rfl
    simp only [dd, Pi.add_apply, h1, h2, zero_add]; rfl
  have hp : ∀ b, pt.{u} (0, b) ≤ w0 := by
    intro b
    refine ⟨le_rfl, ?_⟩
    change tab (if b then 6 else 7) 0 0 = true
    revert b; decide
  have r1 := congrFun (congrFun (fin (0, true) 0 (cst w0) (hp true) le_rfl) 0) PUnit.unit
  have r2 := congrFun (congrFun (fin (0, false) 0 (cst w0) (hp false) le_rfl) 0) PUnit.unit
  rw [ev1] at r1 r2
  have r3 := r1.symm.trans r2
  simp [io, σσ] at r3
end nd
def US (c : Ob.{u}) (t : Bool) : Sieve c where
  arrows x _ := x ≤ ca c t ∨ x ≤ cb c t
  downward_closed h g := h.imp (leOfHom g).trans (leOfHom g).trans

end OMA.P_mo_515360_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515360_c2.main) := by
  intro H
  refine OMA.P_mo_515360_c2.nd (H (D := OMA.P_mo_515360_c2.Ob)
    (fun c => {U | ∃ t, U = OMA.P_mo_515360_c2.US c t}) ?_ (OMA.P_mo_515360_c2.AA OMA.P_mo_515360_c2.pt)
    (fun X Y i hi a => OMA.P_mo_515360_c2.AA_inj OMA.P_mo_515360_c2.hpt X Y i hi a) ?_
    (U := OMA.P_mo_515360_c2.US OMA.P_mo_515360_c2.w0 true) ⟨true, rfl⟩ ?_)
  · rintro c d f U ⟨t, rfl⟩
    obtain ⟨t', h1, h2⟩ := OMA.P_mo_515360_c2.cr c d (CategoryTheory.leOfHom f) t
    refine ⟨OMA.P_mo_515360_c2.US d t', ⟨t', rfl⟩, ?_⟩
    intro x g hg
    rcases hg with hg | hg
    · exact h1.imp hg.trans hg.trans
    · exact h2.imp hg.trans hg.trans
  · rintro c U ⟨t, rfl⟩
    exact OMA.P_mo_515360_c2.desc OMA.P_mo_515360_c2.hpt _ (OMA.P_mo_515360_c2.ca_le c t)
      (OMA.P_mo_515360_c2.cb_le c t) (OMA.P_mo_515360_c2.cv_a c t) (OMA.P_mo_515360_c2.cv_b c t)
      (OMA.P_mo_515360_c2.ci c t) (OMA.P_mo_515360_c2.cP c t) (fun x h => Iff.rfl)
  · intro x f hf; exact Or.inl hf

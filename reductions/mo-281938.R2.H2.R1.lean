import OMAReductions.R_mo_281938_R2

/-!
OpenAI, openai/math (Apache-2.0), lean/OAI/NumberTheory/Transcendence
https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean
Lean port by laurilehtinen, https://github.com/lefttosolve2/open-math-agents/pull/383012
Modified for this result. Modules are regrouped by their mathematical dependencies.
-/

-- Tensor.Diagonal.DSL
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ α : Type}
public abbrev Signals (σ : Type) := Set (σ → Bool)
public def available (S : Signals σ) : Signals σ :=
  S ∪ Set.range (fun b _ => b)
public inductive Makes (w : ℕ) : Signals σ → ℕ → Signals σ → Prop
  | stop {S : Signals σ} {k} {D} (h : D ⊆ available S) : Makes w S k D
  | step {S : Signals σ} {k} {D} {n : ℕ} (hn : n ≤ max 4 w)
      (A : Fin n → σ → Bool) (hA : ∀ i, A i ∈ available S) (f : (Fin n → Bool) → Bool)
      (h : Makes w (insert (fun x => f (A · x)) S) k D) : Makes w S (k+1) D
public def Bit (w : ℕ) (S : Signals σ) (k : ℕ) (b : σ → Bool) : Prop := Makes w S k {b}
public def Test (w : ℕ) (S : Signals σ) (k : ℕ) (P : σ → Prop) : Prop :=
  Bit w S k (fun x => decide (P x))
public def Digits (w : ℕ) (S : Signals σ) (k : ℕ) (z : σ → ℤ) : Prop :=
  ∀ i, Bit w S k (fun x => (z x).testBit i)
public structure Codec (α : Type) where
  idx : Type
  [finite : Finite idx]
  val : α → idx → Bool
  inj : Function.Injective val
public noncomputable instance _inst_c47a_finite_1 : ∀ {α : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec α), Finite.{1} self.idx := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.finite
public def coords (I : Type) : Signals (I → Bool) :=
  Set.range fun i u => u i
namespace Codec
variable {β : Type} (c : Codec α)
public def len : ℕ := Nat.card c.idx
public def ofFn (x : σ → α) : Signals σ := Set.range fun i s => c.val (x s) i
public def src : Signals α := c.ofFn id
public def Easy (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → α) : Prop :=
  ∀ i, Bit w S k (fun s => c.val (x s) i)
public structure Fast (c : Codec α) (w k : ℕ) : Prop where
  len_le : c.len ≤ k
  test : Test w (coords c.idx) k (fun u => u ∈ Set.range c.val)
public def word (I : Type) [Finite I] : Codec (I → Bool) where
  idx := I
  val := id
  inj := Function.injective_id
public def bool : Codec Bool where
  idx := Unit
  val b _ := b
  inj _ _ h := congrFun h ()
public def trivial (α : Type) [Subsingleton α] : Codec α where
  idx := Empty
  val _ := Empty.elim
  inj _ _ _ := Subsingleton.elim _ _
public def restrict (f : β → α) (hf : Function.Injective f) : Codec β where
  idx := c.idx
  val b := c.val (f b)
  inj := c.inj.comp hf
public def equiv (e : β ≃ α) : Codec β :=
  c.restrict _ e.injective
public def subtype (p : α → Prop) : Codec {a // p a} :=
  c.restrict _ Subtype.val_injective
public def prod (d : Codec β) : Codec (α × β) where
  idx := c.idx ⊕ d.idx
  val p := Sum.elim (c.val p.1) (d.val p.2)
  inj _ _ h :=
    Prod.ext
      (c.inj (funext fun i => congrFun h (.inl i)))
      (d.inj (funext fun j => congrFun h (.inr j)))
public def pi {I : Type} [Finite I] {A : I → Type} (d : ∀ i, Codec (A i)) :
    Codec (∀ i, A i) where
  idx := Σ i, (d i).idx
  val x ij := (d ij.1).val (x ij.1) ij.2
  inj _ _ h := funext fun i => (d i).inj (funext fun j => congrFun h ⟨i, j⟩)
public def option : Codec (Option α) where
  idx := Unit ⊕ c.idx
  val x := Sum.elim (fun _ => x.isSome) (Option.elim x (fun _ => false) c.val)
  inj := by
    intro x y h
    have he : x.isSome = y.isSome := congrFun h (.inl ())
    cases x <;> cases y
    · rfl
    · cases he
    · cases he
    · exact congrArg some (c.inj (funext fun i => congrFun h (.inr i)))
public def sum (d : Codec β) : Codec (α ⊕ β) :=
  (c.option.prod d.option).restrict
    (Sum.elim (fun x => (some x, none)) (fun x => (none, some x))) (by
      rintro (x|x) (y|y) <;> simp)
end Codec
theorem finBit_hi {m i : ℕ} (x : Fin m) (hi : Nat.clog 2 m ≤ i) :
    x.val.testBit i = false :=
  Nat.testBit_lt_two_pow (x.isLt.trans_le ((Nat.clog_le_iff_le_pow (by decide)).mp hi))
public def Codec.fin (m : ℕ) : Codec (Fin m) where
  idx := Fin (Nat.clog 2 m)
  val x i := x.val.testBit i
  inj x y h := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    cases lt_or_ge i (Nat.clog 2 m) with
    | inl hi => exact congrFun h ⟨i, hi⟩
    | inr hi => rw [finBit_hi x hi, finBit_hi y hi]
public def Codec.tiny (α : Type) [Finite α] : Codec α :=
  (Codec.fin (Nat.card α)).equiv (Finite.equivFin α)
public abbrev Signed (n : ℕ) := {z : ℤ // z.natAbs ≤ 2^n}
theorem testBit_hi {x : ℤ} {n i : ℕ} (hx : x.natAbs ≤ 2^n) (hi : n < i) :
    x.testBit i = decide (x < 0) := by
  have h := hx.trans_lt (Nat.pow_lt_pow_right (by decide) hi)
  cases x with
  | ofNat x =>
    rw [decide_eq_false (not_lt_of_ge (show (0:ℤ) ≤ Int.ofNat x from Int.natCast_nonneg x))]
    exact Nat.testBit_lt_two_pow (show x < 2^i from h)
  | negSucc x =>
    have : x < 2^i := by omega
    simp [Int.testBit, Nat.testBit_lt_two_pow this]
public def Codec.signed (n : ℕ) : Codec (Signed n) where
  idx := Fin (n+2)
  val z i := z.val.testBit i
  inj := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have eqm (i : ℕ) (hi : i < n+2) : x.testBit i = y.testBit i :=
      congrFun h ⟨i,hi⟩
    have hs : (x < 0) = (y < 0) := by
      have ht := eqm (n+1) (by omega)
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)] at ht
      simpa using ht
    have eq (i : ℕ) : x.testBit i = y.testBit i := by
      by_cases hi : i < n+2
      · exact eqm _ hi
      rw [testBit_hi hx (by omega), testBit_hi hy (by omega)]
      simp [hs]
    apply Subtype.ext
    change x = y
    cases x <;> cases y
    · exact congrArg _ (Nat.eq_of_testBit_eq eq)
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg x)) (hs.mpr (Int.negSucc_lt_zero _)))
    · rename_i x y; exact False.elim ((not_lt_of_ge (Int.natCast_nonneg y)) (hs.mp (Int.negSucc_lt_zero _)))
    · exact congrArg _ (Nat.eq_of_testBit_eq (fun i => by simpa [Int.testBit] using eq i))
theorem Codec.finite_dom (c : Codec α) : Finite α :=
  Finite.of_injective c.val c.inj
public instance (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom
variable {S D E : Signals σ} {w k : ℕ}
theorem available_sup (h : S ⊆ available D) : available S ⊆ available D := by
  rintro b (hb|hb)
  · exact h hb
  · exact .inr hb
theorem available_insert (A : Signals σ) (b : σ → Bool) :
    available (insert b A) = insert b (available A) := by
  ext
  simp only [available, Set.mem_union, Set.mem_insert_iff, or_assoc]
namespace Makes
theorem weaken (h : Makes w S k D) {w' k' : ℕ} {S' D' : Signals σ}
    (hw : w ≤ w') (hs : S ⊆ available S') (hk : k ≤ k')
    (hd : D' ⊆ D ∪ available S') : Makes w' S' k' D' := by
  induction h generalizing k' S' with
  | stop hd₀ =>
    exact .stop (hd.trans (Set.union_subset (hd₀.trans (available_sup hs)) (Set.Subset.refl _)))
  | step hn A hA f _ ih =>
    obtain _|k' := k'
    · omega
    apply step (hn.trans (max_le_max le_rfl hw)) A (fun i => available_sup hs (hA i)) f
    apply ih _ (Nat.le_of_succ_le_succ hk)
    · rw [available_insert]
      exact hd.trans (Set.union_subset_union_right _ (Set.subset_insert _ _))
    · rw [available_insert]
      exact Set.insert_subset_insert hs
theorem mono (h : Makes w S k D) {k' : ℕ} (hk : k ≤ k') : Makes w S k' D :=
  h.weaken le_rfl Set.subset_union_left hk Set.subset_union_left
theorem widen (h : Makes w S k D) {w' : ℕ} (hw : w ≤ w') : Makes w' S k D :=
  h.weaken hw Set.subset_union_left le_rfl Set.subset_union_left
theorem more (h : Makes w S k D) {S' : Signals σ} (hs : S ⊆ S') : Makes w S' k D :=
  h.weaken le_rfl (hs.trans Set.subset_union_left) le_rfl Set.subset_union_left
theorem sub (h : Makes w S k D) (he : E ⊆ D) : Makes w S k E :=
  h.weaken le_rfl Set.subset_union_left le_rfl (he.trans Set.subset_union_left)
theorem keep (h : Makes w S k D) : Makes w S k (S ∪ D) :=
  h.weaken le_rfl Set.subset_union_left le_rfl
    (Set.union_subset (Set.subset_union_left.trans Set.subset_union_right) Set.subset_union_left)
theorem refl : Makes w S k S := .stop Set.subset_union_left
theorem trans {k' : ℕ} (h : Makes w S k D) (g : Makes w D k' E) : Makes w S (k + k') E := by
  induction h with
  | stop hs =>
    exact g.weaken le_rfl hs (Nat.le_add_left ..) Set.subset_union_left
  | step hn A hA f _ ih =>
    rw [Nat.succ_add]
    exact step hn A hA f (ih g)
theorem union (h : Makes w S k D) {k' : ℕ} (g : Makes w S k' E) : Makes w S (k + k') (D ∪ E) :=
  h.keep.trans (((g.more Set.subset_union_left).keep).sub
    (Set.union_subset_union_left _ Set.subset_union_right))
theorem bit (h : Makes w S k D) {b : σ → Bool} (hb : b ∈ D) : Bit w S k b :=
  h.sub (Set.singleton_subset_iff.mpr hb)
end Makes
namespace Bit
variable {b : σ → Bool}
theorem mono (h : Bit w S k b) {k' : ℕ} (hk : k ≤ k') : Bit w S k' b :=
  Makes.mono h hk
theorem widen (h : Bit w S k b) {w' : ℕ} (hw : w ≤ w') : Bit w' S k b :=
  Makes.widen h hw
theorem more (h : Bit w S k b) (hs : S ⊆ D) : Bit w D k b :=
  Makes.more h hs
theorem const (a : Bool) : Bit w S k (fun _ => a) :=
  Makes.stop (Set.singleton_subset_iff.mpr (.inr ⟨a, rfl⟩))
theorem congr (h : Bit w S k b) {b' : σ → Bool} (he : ∀ s, b s = b' s) :
    Bit w S k b' :=
  (funext he : b = b') ▸ h
theorem after (h : Bit w D k b) {j : ℕ} (g : Makes w S j D) : Bit w S (j+k) b :=
  g.trans h
theorem input (hb : b ∈ S) : Bit w S k b :=
  Makes.refl.bit hb
theorem coord {I : Type} (i : I) : Bit w (coords I) k (fun u => u i) :=
  input ⟨i, rfl⟩
theorem src (c : Codec α) (i : c.idx) : Bit w c.src k (fun a => c.val a i) :=
  input ⟨i, rfl⟩
end Bit
namespace Test
variable {P : σ → Prop}
theorem mono (h : Test w S k P) {k' : ℕ} (hk : k ≤ k') : Test w S k' P :=
  Bit.mono h hk
theorem widen (h : Test w S k P) {w' : ℕ} (hw : w ≤ w') : Test w' S k P :=
  Bit.widen h hw
theorem more (h : Test w S k P) (hs : S ⊆ D) : Test w D k P :=
  Bit.more h hs
theorem const (p : Prop) : Test w S k (fun _ => p) := Bit.const _
theorem congr (h : Test w S k P) {Q : σ → Prop} (he : ∀ s, P s ↔ Q s) : Test w S k Q :=
  (funext (fun s => propext (he s)) : P = Q) ▸ h
theorem after (h : Test w D k P) {j : ℕ} (g : Makes w S j D) : Test w S (j+k) P :=
  Bit.after h g
theorem bit (h : Test w S k P) [DecidablePred P] :
    Bit w S k (fun s => decide (P s)) :=
  Bit.congr h (by intro; exact decide_eq_decide.mpr Iff.rfl)
end Test
theorem Bit.test {b : σ → Bool} (h : Bit w S k b) : Test w S k (fun s => b s = true) :=
  h.congr (by intro s; simp)
theorem test_bit_iff {b : σ → Bool} :
    Test w S k (fun s => b s = true) ↔ Bit w S k b :=
  ⟨fun h => h.bit.congr (by simp), Bit.test⟩
namespace Digits
variable {x : σ → ℤ}
theorem mono (h : Digits w S k x) {k' : ℕ} (hk : k ≤ k') : Digits w S k' x :=
  fun i => (h i).mono hk
theorem widen (h : Digits w S k x) {w' : ℕ} (hw : w ≤ w') : Digits w' S k x :=
  fun i => (h i).widen hw
theorem more (h : Digits w S k x) (hs : S ⊆ D) : Digits w D k x :=
  fun i => (h i).more hs
theorem const (a : ℤ) : Digits w S k (fun _ => a) := fun _ => Bit.const _
theorem congr (h : Digits w S k x) {y : σ → ℤ} (he : ∀ s, x s = y s) : Digits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : Digits w D k x) {j : ℕ} (g : Makes w S j D) : Digits w S (j+k) x :=
  fun i => (h i).after g
end Digits
namespace Codec.Easy
variable {c : Codec α} {x : σ → α}
theorem mono (h : c.Easy w S k x) {k' : ℕ} (hk : k ≤ k') : c.Easy w S k' x :=
  fun i => (h i).mono hk
theorem widen (h : c.Easy w S k x) {w' : ℕ} (hw : w ≤ w') : c.Easy w' S k x :=
  fun i => (h i).widen hw
theorem more (h : c.Easy w S k x) (hs : S ⊆ D) : c.Easy w D k x :=
  fun i => (h i).more hs
theorem const (a : α) : c.Easy w S k (fun _ => a) := fun _ => Bit.const _
theorem congr (h : c.Easy w S k x) {y : σ → α} (he : ∀ s, x s = y s) : c.Easy w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : c.Easy w D k x) {j : ℕ} (g : Makes w S j D) : c.Easy w S (j+k) x :=
  fun i => (h i).after g
end Codec.Easy
theorem Codec.Easy.id (c : Codec α) : c.Easy w c.src k id := Bit.src c
namespace Codec.Fast
variable {c : Codec α}
theorem mono (h : c.Fast w k) {k' : ℕ} (hk : k ≤ k') : c.Fast w k' :=
  ⟨h.len_le.trans hk, h.test.mono hk⟩
theorem widen (h : c.Fast w k) {w' : ℕ} (hw : w ≤ w') : c.Fast w' k :=
  ⟨h.len_le, h.test.widen hw⟩
end Codec.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Flavor
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public inductive Flavor
| dyadic
| residue (m : ℕ) (hm : 2 ≤ m)
public class Working (f : outParam Flavor) : Prop
public instance (priority := low) : Working .dyadic := ⟨⟩
variable {flavor : Flavor}
public noncomputable def cash [Working flavor] (e : ℤ) : ℝ :=
  match flavor with
  | .dyadic => 2 ^ e
  | .residue .. => if e = 0 then 1 else 0
@[simp]
lemma cash_zero [Working flavor] : cash 0 = 1 := by
  cases flavor <;> simp [cash]
public def modulus [Working flavor] : ℕ :=
  match flavor with
  | .dyadic => 2
  | .residue m _ => m
lemma two_le_modulus [Working flavor] : 2 ≤ modulus := by
  cases flavor with
  | dyadic => exact le_rfl
  | residue _ h => exact h
public def Expands [Working flavor] {I : Type} [Fintype I] (x : ℤ) (e v : I → ℤ) : Prop :=
  match flavor with
  | .dyadic => (x : ℝ) = ∑ i, (2 : ℝ) ^ e i * v i
  | .residue m _ => (∀ i, e i = 0) ∧ (x : ZMod m) = ∑ i, (v i : ZMod m)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- Tensor.Diagonal.Map
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public abbrev Port := Fin 4
public abbrev Dart (V : Type) := V × Port
variable {I V W α β : Type}
public abbrev onDart (f : V → W) (d : Dart V) : Dart W := (f d.1, d.2)
public structure Map (V : Type) where
  flip : Dart V → Dart V
  involutive : Function.Involutive flip
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.ext {V : Type} {G H : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map V} : Eq.{1} G.flip H.flip → Eq.{1} G H := by cases G; cases H; intros; simp_all
public structure Env (α : Type) where
  self : α
  nbr : Port → α × Port
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env.ext {α : Type} {x y : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Env α} : Eq.{1} x.self y.self → Eq.{1} x.nbr y.nbr → Eq.{1} x y := by cases x; cases y; intros; simp_all
public def Env.map (f : α → β) (e : Env α) : Env β := ⟨f e.self, fun i => onDart f (e.nbr i)⟩
@[simp] theorem Env.self_map (f : α → β) (e : Env α) : (e.map f).self = f e.self := rfl
@[simp] theorem Env.nbr_map (f : α → β) (e : Env α) (i : Port) :
    (e.map f).nbr i = (f (e.nbr i).1, (e.nbr i).2) := rfl
public def Env.equiv : Env α ≃ α × (Port → α × Port) where
  toFun e := (e.self, e.nbr)
  invFun p := ⟨p.1, p.2⟩
public instance [Finite α] : Finite (Env α) := Finite.of_equiv _ Env.equiv.symm
theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]
namespace Map
variable (G : Map V)
@[simp] theorem flip_flip (d : Dart V) : G.flip (G.flip d) = d := G.involutive d
public def env (L : V → α) (v : V) : Env α := ⟨L v, fun i => onDart L (G.flip (v, i))⟩
@[simp] theorem env_self (L : V → α) (v : V) : (G.env L v).self = L v := rfl
@[simp] theorem env_nbr (L : V → α) (v : V) (i : Port) :
    (G.env L v).nbr i = (L (G.flip (v, i)).1, (G.flip (v, i)).2) := rfl
theorem env_map (L : V → α) (f : α → β) (v : V) :
    (G.env L v).map f = G.env (fun v => f (L v)) v := rfl
public def Adj (x y : V) := ∃ i, (G.flip (x, i)).1 = y
public def Reach := Relation.ReflTransGen G.Adj
public def Preconn := ∀ x y, G.Reach x y
theorem adj_flip (d : Dart V) : G.Adj d.1 (G.flip d).1 := ⟨d.2, rfl⟩
variable {G} {x y z : V}
theorem Adj.reach (h : G.Adj x y) : G.Reach x y := .tail .refl h
theorem reach_flip (G : Map V) (d : Dart V) : G.Reach d.1 (G.flip d).1 := (G.adj_flip d).reach
theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))
theorem Reach.refl (x : V) : G.Reach x x := Relation.ReflTransGen.refl
@[simp] theorem reach_refl (G : Map V) (x : V) : G.Reach x x := .refl x
theorem Reach.trans (h : G.Reach x y) (h' : G.Reach y z) : G.Reach x z :=
  Relation.ReflTransGen.trans h h'
theorem Reach.induct (h : G.Reach x y) {P : V → Prop} (base : P x)
    (step : ∀ (v : V) (i : Port), P v → P (G.flip (v, i)).1) : P y := by
  induction h with
  | refl => exact base
  | tail _ s ih =>
    rcases s with ⟨i, rfl⟩
    exact step _ i ih
theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv
theorem Reach.map (h : G.Reach x y) {H : Map W} (f : V → W)
    (he : ∀ d, H.Reach (f d.1) (f (G.flip d).1)) :
    H.Reach (f x) (f y) :=
  h.induct (P := fun y => H.Reach (f x) (f y)) (.refl _) fun v i hv => hv.trans (he (v, i))
theorem Reach.const (h : G.Reach x y) (f : V → α)
    (hc : ∀ d, f d.1 = f (G.flip d).1) : f x = f y :=
  h.induct (P := fun y => f x = f y) rfl fun v i hv => hv.trans (hc (v, i))
public def induce (G : Map V) (p : V → Prop) : Map (Subtype p) := by
  classical
  let f : Dart (Subtype p) → Dart (Subtype p) :=
    fun d => if h : p (G.flip (d.1, d.2)).1 then
      (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2)
    else d
  refine ⟨f, fun d => ?_⟩
  rcases d with ⟨⟨x, hx⟩, i⟩
  by_cases h : p (G.flip (x, i)).1 <;> simp [f, h, hx]
theorem induce_flip_of_pos (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = (⟨(G.flip (d.1, d.2)).1, h⟩, (G.flip (d.1, d.2)).2) := by
  simp [induce, h]
theorem induce_flip_of_neg (G : Map V) (p : V → Prop) (d : Dart (Subtype p))
    (h : ¬p (G.flip (d.1, d.2)).1) :
    (G.induce p).flip d = d := by
  simp [induce, h]
public def Part (G : Map V) (p : V → I) : Prop :=
  ∀ i, (G.induce (p · = i)).Preconn
public def rename (G : Map V) (e : V ≃ W) : Map W where
  flip d := onDart e (G.flip (e.symm d.1, d.2))
  involutive := fun d => by simp [onDart]
theorem rename_flip (G : Map V) (e : V ≃ W) (d : Dart W) :
    (G.rename e).flip d = onDart e (G.flip (e.symm d.1, d.2)) := rfl
theorem rename_flip_apply (G : Map V) (e : V ≃ W) (d : Dart V) :
    (G.rename e).flip (e d.1, d.2) = onDart e (G.flip d) := by simp [rename_flip]
theorem rename_env (G : Map V) (e : V ≃ W) (L : W → α) (v : V) :
    (G.rename e).env L (e v) = G.env (L ∘ e) v := by
  simp [env, rename_flip, onDart]
theorem Preconn.rename (h : G.Preconn) (e : V ≃ W) : (G.rename e).Preconn := by
  intro x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  apply (h x y).map e
  intro d
  simpa [rename_flip, onDart] using (G.rename e).reach_flip (e d.1, d.2)
end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.PatchCrossing
section
section
noncomputable section
open Filter
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Crossing
public abbrev Label (w : ℕ) := Fin (2 ^ w)
public abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ
public structure Term (w : ℕ) where
  u : ℕ
  v : ℕ
  width : u + v ≤ w
  t₁ : Table w u v
  t₂ : Table w u v
  t₃ : Table w u v
  t₄ : Table w u v
  e : ℤ
public def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b
public def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))
end Crossing
open Crossing
public def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹
public class NoCrossing : Prop where
  impossible : ¬ CrossingRule
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Scale
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public noncomputable def peak : ℕ :=
  Classical.choose (⟨10 ^ 1000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 1000)
public noncomputable def gap : ℕ :=
  Classical.choose (⟨10 ^ 900, rfl⟩ : ∃ x : ℕ, x = 10 ^ 900)
public noncomputable def horizon : ℕ :=
  Classical.choose (⟨10 ^ 5000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 5000)
theorem peak_eq : peak = 10 ^ 1000 :=
  Classical.choose_spec (⟨10 ^ 1000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 1000)
theorem gap_eq : gap = 10 ^ 900 :=
  Classical.choose_spec (⟨10 ^ 900, rfl⟩ : ∃ x : ℕ, x = 10 ^ 900)
theorem horizon_eq : horizon = 10 ^ 5000 :=
  Classical.choose_spec (⟨10 ^ 5000, rfl⟩ : ∃ x : ℕ, x = 10 ^ 5000)
theorem ten_pow_le {a b : ℕ} (h : a ≤ b) : (10 : ℕ) ^ a ≤ 10 ^ b :=
  Nat.pow_le_pow_right (by decide) h
theorem ten_pow_lt {a b : ℕ} (h : a < b) : (10 : ℕ) ^ a < 10 ^ b :=
  Nat.pow_lt_pow_right (by decide) h
theorem ten_pow_pos (a : ℕ) : 0 < (10 : ℕ) ^ a :=
  Nat.pow_pos (by decide)
theorem mul_ten_pow_le {c a b : ℕ} (hab : a ≤ b) (hc : c ≤ 10 ^ (b - a)) :
    c * 10 ^ a ≤ 10 ^ b := by
  calc
    c * 10 ^ a ≤ 10 ^ (b - a) * 10 ^ a := Nat.mul_le_mul_right _ hc
    _ = 10 ^ b := by rw [← pow_add, Nat.sub_add_cancel hab]
theorem add_ten_pow_le {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    (10 : ℕ) ^ a + 10 ^ b ≤ 10 ^ c := by
  have h2 : 2 * 10 ^ (c - 1) ≤ 10 ^ c := by
    calc
      2 * 10 ^ (c - 1) ≤ 10 * 10 ^ (c - 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 10 ^ c := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h1 := ten_pow_le (show a ≤ c - 1 by omega)
  have h3 := ten_pow_le (show b ≤ c - 1 by omega)
  omega
theorem div_ten_pow_le {a b c : ℕ} (h : a ≤ b + c) :
    (10 : ℕ) ^ a / 10 ^ b ≤ 10 ^ c :=
  Nat.div_le_of_le_mul (by rw [← pow_add]; exact ten_pow_le h)
theorem ten_pow_le_div {a b c : ℕ} (h : b + c ≤ a) :
    (10 : ℕ) ^ c ≤ 10 ^ a / 10 ^ b :=
  (Nat.le_div_iff_mul_le (ten_pow_pos b)).mpr (by rw [← pow_add, add_comm]; exact ten_pow_le h)
theorem two_pow_le_ten_pow {a b : ℕ} (h : a ≤ 3 * b) : 2 ^ a ≤ 10 ^ b := by
  calc
    2 ^ a ≤ 2 ^ (3 * b) := Nat.pow_le_pow_right (by decide) h
    _ = 8 ^ b := by rw [pow_mul]; rfl
    _ ≤ 10 ^ b := Nat.pow_le_pow_left (by decide) b
theorem peak_pos : 0 < peak := peak_eq ▸ ten_pow_pos _
theorem gap_pos : 0 < gap := gap_eq ▸ ten_pow_pos _
theorem horizon_pos : 0 < horizon := horizon_eq ▸ ten_pow_pos _
theorem gap_le_peak : gap ≤ peak := by
  rw [gap_eq, peak_eq]; exact ten_pow_le (by decide)
theorem peak_le_horizon : peak ≤ horizon := by
  rw [peak_eq, horizon_eq]; exact ten_pow_le (by decide)
theorem ten_pow_le_peak {a : ℕ} (h : a ≤ 1000) : 10 ^ a ≤ peak := by
  rw [peak_eq]; exact ten_pow_le h
theorem ten_pow_le_gap {a : ℕ} (h : a ≤ 900) : 10 ^ a ≤ gap := by
  rw [gap_eq]; exact ten_pow_le h
theorem ten_pow_le_horizon {a : ℕ} (h : a ≤ 5000) : 10 ^ a ≤ horizon := by
  rw [horizon_eq]; exact ten_pow_le h
public structure Scale where
  T : ℕ
  B : ℕ → ℕ
  B_eq (i) : B i = 2^(i*T)
  far : ℕ
  far_large : horizon ≤ far
  T_large : far < T
  T_small : T ^ far < B 1
namespace Scale
variable (s : Scale)
public noncomputable abbrev n := s.B peak
public abbrev L := s.B 1000000
public def N := 2 ^ s.L
public abbrev pid := Fin s.L → Bool
public abbrev Input := s.pid → Bool
public abbrev D := s.N ^ 2
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]
theorem horizon_lt_T : horizon < s.T :=
  s.far_large.trans_lt s.T_large
theorem T_pos : 0 < s.T := Nat.zero_le _ |>.trans_lt s.T_large
theorem two_le_T : 2 ≤ s.T := by
  have h : 2 ≤ horizon := by rw [horizon_eq]; exact (by decide : 2 ≤ 10 ^ 1) |>.trans (ten_pow_le (by decide))
  exact h.trans s.horizon_lt_T.le
theorem B_zero : s.B 0 = 1 := by rw [s.B_eq, Nat.zero_mul, Nat.pow_zero]
theorem B_one : s.B 1 = 2^s.T := by rw [s.B_eq, Nat.one_mul]
theorem B_pos (i : ℕ) : 0 < s.B i := s.B_eq i ▸ Nat.pow_pos (by decide)
theorem two_le_B {i : ℕ} (hi : 1 ≤ i) : 2 ≤ s.B i := by
  have h : 2 ^ 1 ≤ 2 ^ (i * s.T) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_pos hi s.T_pos)
  simpa [s.B_eq] using h
theorem B_add (i j : ℕ) : s.B (i+j) = s.B i * s.B j := by
  rw [s.B_eq, s.B_eq i, s.B_eq j, Nat.add_mul, Nat.pow_add]
theorem B_mul (i j : ℕ) : s.B (i*j) = s.B i ^ j := by
  rw [s.B_eq, s.B_eq i, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm j s.T, ← Nat.mul_assoc]
theorem B_strictMono : StrictMono s.B := by
  intro i j h
  rw [s.B_eq i, s.B_eq j]
  exact Nat.pow_lt_pow_right (by decide) ((Nat.mul_lt_mul_right s.T_pos).mpr h)
theorem B_mono : Monotone s.B := s.B_strictMono.monotone
theorem L_pos : 0 < s.L := s.B_pos _
theorem n_pos : 0 < s.n := s.B_pos _
theorem N_pos : 0 < s.N := Nat.pow_pos (by decide)
theorem T_lt_B1 : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
theorem T_le_B {i : ℕ} (hi : 1 ≤ i) : s.T ≤ s.B i :=
  s.T_lt_B1.le.trans (s.B_mono hi)
theorem T_pow_lt_B1 {d : ℕ} (hd : d ≤ horizon) : s.T ^ d < s.B 1 :=
  (Nat.pow_le_pow_right s.T_pos (hd.trans s.far_large)).trans_lt s.T_small
theorem lit_le_T {c : ℕ} (hc : c ≤ horizon) : c ≤ s.T :=
  hc.trans s.horizon_lt_T.le
theorem lit_le_B {c i : ℕ} (hc : c ≤ horizon) (hi : 1 ≤ i) : c ≤ s.B i :=
  (s.lit_le_T hc).trans (s.T_le_B hi)
theorem B_mul_le {i j k : ℕ} (h : i + j ≤ k) : s.B i * s.B j ≤ s.B k :=
  s.B_add i j ▸ s.B_mono h
theorem B_add_le {i j k : ℕ} (hi : i + 1 ≤ k) (hj : j + 1 ≤ k) :
    s.B i + s.B j ≤ s.B k := by
  have h1 : s.B i ≤ s.B (k - 1) := s.B_mono (by omega)
  have h2 : s.B j ≤ s.B (k - 1) := s.B_mono (by omega)
  calc
    s.B i + s.B j ≤ 2 * s.B (k - 1) := by omega
    _ ≤ s.B 1 * s.B (k - 1) := Nat.mul_le_mul_right _ (s.two_le_B le_rfl)
    _ = s.B k := by rw [← s.B_add, show 1 + (k - 1) = k by omega]
theorem mul_B_le {c i k : ℕ} (hc : c ≤ s.B (k - i)) (hik : i ≤ k) :
    c * s.B i ≤ s.B k := by
  calc
    c * s.B i ≤ s.B (k - i) * s.B i := Nat.mul_le_mul_right _ hc
    _ = s.B k := by rw [← s.B_add, Nat.sub_add_cancel hik]
theorem B_pow_le {i d k : ℕ} (h : i * d ≤ k) : s.B i ^ d ≤ s.B k :=
  s.B_mul i d ▸ s.B_mono h
theorem B_far_lt_N : s.B s.far < s.N := by
  rw [s.B_eq]
  apply Nat.pow_lt_pow_right (by decide)
  calc
    s.far * s.T < s.B 1 * s.B 1 := by
      have ht : s.T < s.B 1 := s.B_one ▸ Nat.lt_two_pow_self
      exact (Nat.mul_le_mul_right s.T s.T_large.le).trans_lt (Nat.mul_self_lt_mul_self ht)
    _ ≤ s.L := by rw [← s.B_add]; exact s.B_mono (by decide)
theorem B_le_N {i : ℕ} (hi : i ≤ horizon) : s.B i ≤ s.N :=
  (s.B_mono (hi.trans s.far_large)).trans s.B_far_lt_N.le
theorem two_pow_le_B {a i : ℕ} (h : a ≤ i * s.T) : 2 ^ a ≤ s.B i :=
  s.B_eq i ▸ Nat.pow_le_pow_right (by decide) h
theorem two_pow_mul_le_B {a i : ℕ} (h : a ≤ i) : 2 ^ a ≤ s.B i :=
  s.two_pow_le_B (h.trans (Nat.le_mul_of_pos_right i s.T_pos))
theorem B_le_two_pow_B {i : ℕ} : s.B i ≤ 2 ^ s.B i :=
  Nat.le_of_lt Nat.lt_two_pow_self
theorem L_le_B_mul_T {i : ℕ} (hi : 1000000 ≤ i) : s.L ≤ s.B i :=
  s.B_mono hi
theorem mul_T_le_B {c i : ℕ} (hc : c ≤ horizon) (hi : 2 ≤ i) : c * s.T ≤ s.B i :=
  calc
    c * s.T ≤ s.B 1 * s.B 1 := Nat.mul_le_mul (s.lit_le_B hc le_rfl) s.T_lt_B1.le
    _ = s.B 2 := (s.B_add 1 1).symm
    _ ≤ s.B i := s.B_mono hi
theorem N_eq_two_pow_L : s.N = 2 ^ s.L := rfl
theorem D_eq_two_pow : s.D = 2 ^ (2 * s.L) := by
  rw [D, N, ← pow_mul, Nat.mul_comm]
theorem D_le_B_pow : s.D ≤ s.N ^ 2 := le_rfl
theorem mul_N_le_two_pow {c k : ℕ} (hc : c ≤ s.B 1000000) (hk : 2 * s.L ≤ k) :
    c * s.N ≤ 2 ^ k := by
  have : c ≤ 2 ^ s.L := hc.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  calc
    c * s.N ≤ 2 ^ s.L * 2 ^ s.L := Nat.mul_le_mul_right _ this
    _ = 2 ^ (2 * s.L) := by rw [← pow_add, ← Nat.two_mul]
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
theorem pow_two_B_le_pow_two_B {i j : ℕ} (h : i ≤ j) : 2 ^ s.B i ≤ 2 ^ s.B j :=
  Nat.pow_le_pow_right (by decide) (s.B_mono h)
theorem B_add_B_le_ten {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    s.B (10 ^ a) + s.B (10 ^ b) ≤ s.B (10 ^ c) :=
  s.B_add_le
    (le_trans (by have := ten_pow_pos a; omega : 10 ^ a + 1 ≤ 10 ^ a + 10 ^ a)
      (add_ten_pow_le (by omega) (by omega)))
    (le_trans (by have := ten_pow_pos b; omega : 10 ^ b + 1 ≤ 10 ^ b + 10 ^ b)
      (add_ten_pow_le (by omega) (by omega)))
theorem B_mul_B_le_ten {a b c : ℕ} (ha : a + 1 ≤ c) (hb : b + 1 ≤ c) :
    s.B (10 ^ a) * s.B (10 ^ b) ≤ s.B (10 ^ c) :=
  s.B_mul_le (add_ten_pow_le ha hb)
theorem B_mul_B_add_one_le_ten {a b c : ℕ} (ha : a + 2 ≤ c) (hb : b + 2 ≤ c) :
    s.B (10 ^ a) * s.B (10 ^ b) + 1 ≤ s.B (10 ^ c) := by
  rw [← s.B_add]
  have h1 : 1 ≤ s.B (10 ^ a + 10 ^ b) := s.B_pos _
  have h2 : s.B (10 ^ a + 10 ^ b) + 1 ≤ s.B (10 ^ a + 10 ^ b + 1) :=
    (Nat.add_le_add_left h1 _).trans (s.B_add_le le_rfl (by omega))
  refine h2.trans (s.B_mono ?_)
  have h3 : 10 ^ a + 10 ^ b ≤ 10 ^ (c - 1) := add_ten_pow_le (by omega) (by omega)
  have h4 : 1 ≤ 10 ^ (c - 1) := ten_pow_pos _
  have h5 : 10 ^ a + 10 ^ b + 1 ≤ 10 ^ (c - 1) + 10 ^ (c - 1) := Nat.add_le_add h3 h4
  have h6 : 10 ^ (c - 1) + 10 ^ (c - 1) ≤ 10 ^ c :=
    add_ten_pow_le (by omega) (by omega)
  exact h5.trans h6
theorem mul_B_le_ten {m a c : ℕ} (hm : m ≤ horizon) (ha : a + 1 ≤ c) :
    m * s.B (10 ^ a) ≤ s.B (10 ^ c) :=
  calc
    m * s.B (10 ^ a) ≤ s.B 1 * s.B (10 ^ a) := Nat.mul_le_mul_right _ (s.lit_le_B hm le_rfl)
    _ = s.B (1 + 10 ^ a) := (s.B_add 1 _).symm
    _ ≤ s.B (10 ^ c) := s.B_mono (le_trans
      (by have := ten_pow_pos a; omega : 1 + 10 ^ a ≤ 10 ^ a + 10 ^ a)
      (add_ten_pow_le ha ha))
theorem B_add_lit_le {i m k : ℕ} (hm : m ≤ horizon) (hi : i + 1 ≤ k) :
    s.B i + m ≤ s.B k := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [s.B_zero]
    have : 1 + m ≤ s.T := by have := s.horizon_lt_T; omega
    exact (this.trans s.T_lt_B1.le).trans (s.B_mono hi)
  · exact (Nat.add_le_add_left (s.lit_le_B hm le_rfl) _).trans (s.B_add_le hi (by omega))
theorem L_le_B_ten {c : ℕ} (hc : 7 ≤ c) : s.L ≤ s.B (10 ^ c) :=
  s.B_mono (le_trans (by decide : 1000000 ≤ 10 ^ 7) (ten_pow_le hc))
theorem two_pow_B_mul_le_two_pow_B {i j k : ℕ} (hi : i + 1 ≤ k) (hj : j + 1 ≤ k) :
    2 ^ s.B i * 2 ^ s.B j ≤ 2 ^ s.B k := by
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (s.B_add_le hi hj)
theorem mul_two_pow_B_le {m i k : ℕ} (hm : m ≤ s.B i) (hik : i + 1 ≤ k) :
    m * 2 ^ s.B i ≤ 2 ^ s.B k :=
  calc
    m * 2 ^ s.B i ≤ 2 ^ s.B i * 2 ^ s.B i :=
      Nat.mul_le_mul_right _ (hm.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ (s.B i + s.B i) := (pow_add ..).symm
    _ ≤ 2 ^ s.B k := Nat.pow_le_pow_right (by decide) (s.B_add_le hik hik)
theorem B_pow_T_le {i d k : ℕ} (hd : d ≤ horizon) (h : i + 1 ≤ k) :
    s.B i * s.T ^ d ≤ s.B k :=
  calc
    s.B i * s.T ^ d ≤ s.B i * s.B 1 := Nat.mul_le_mul_left _ (s.T_pow_lt_B1 hd).le
    _ = s.B (i + 1) := (s.B_add i 1).symm
    _ ≤ s.B k := s.B_mono h
theorem peak_sub_gap_gap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b < a) (hab_ub : a * b ≤ 10 ^ 20) :
    gap / a + 10 ^ 800 ≤ gap / b := by
  have hdiff : gap / b - gap / a ≥ 10 ^ 880 := by
    have hmul : a * b * 10 ^ 880 ≤ gap := by
      rw [gap_eq]
      exact mul_ten_pow_le (by decide) hab_ub
    have h1 : (gap / a) * (a * b) ≤ gap * b := by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right b (Nat.div_mul_le_self gap a)
    have h2 : gap * a < (gap / b + 1) * (a * b) := by
      have hdiv : gap = (gap / b) * b + gap % b := by rw [mul_comm]; exact (Nat.div_add_mod gap b).symm
      have hmod : gap % b < b := Nat.mod_lt _ (by omega)
      have hlt : gap < (gap / b + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      calc
        gap * a < ((gap / b + 1) * b) * a := Nat.mul_lt_mul_of_pos_right hlt (by omega)
        _ = (gap / b + 1) * (a * b) := by rw [mul_assoc, mul_comm b a]
    have h3 : gap * (a - b) + gap * b = gap * a := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hab.le]
    have h4 : gap ≤ gap * (a - b) := Nat.le_mul_of_pos_right _ (by omega)
    have h6 : gap / a + 10 ^ 880 < gap / b + 1 := by
      apply Nat.lt_of_mul_lt_mul_right (a := a * b)
      rw [Nat.add_mul]
      calc
        gap / a * (a * b) + 10 ^ 880 * (a * b)
            ≤ gap * b + gap := Nat.add_le_add h1 ((Nat.mul_comm (10 ^ 880) (a * b)).le.trans hmul)
        _ ≤ gap * b + gap * (a - b) := Nat.add_le_add_left h4 _
        _ = gap * a := by rw [Nat.add_comm, h3]
        _ < (gap / b + 1) * (a * b) := h2
    omega
  have hle : gap / a ≤ gap / b := Nat.div_le_div_left hab.le (by omega)
  have h800 : 10 ^ 800 ≤ 10 ^ 880 := ten_pow_le (by decide)
  omega
theorem peak_sub_gap_add_le {a b k : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b < a)
    (hab_ub : a * b ≤ 10 ^ 20) (hk : k ≤ 10 ^ 800) :
    peak - gap / b + k ≤ peak - gap / a := by
  have h1 := peak_sub_gap_gap ha hb hab hab_ub
  have h2 : gap / b ≤ peak := (Nat.div_le_self _ _).trans gap_le_peak
  omega
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

-- Tensor.WireGeometry.Defs
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public abbrev Distance (I : Type) := I → I → ℝ
variable {I J : Type}
public def Distance.pull (d : Distance J) (f : I → J) : Distance I := fun x y => d (f x) (f y)
public structure IsPseudo (d : Distance I) : Prop where
  self : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  triangle : ∀ x y z, d x z ≤ d x y + d y z
public abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle
theorem isPseudo_dist (I : Type) [PseudoMetricSpace I] : IsPseudo (dist : Distance I) :=
  ⟨dist_self, dist_comm, dist_triangle⟩
public def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e
public def Between (d : Distance I) (a b z : I) (t : ℝ) : Prop :=
  d a z = t * d a b ∧ d z b = (1-t) * d a b
public structure WireLaws (d : Distance I) : Prop extends IsPseudo d where
  convex : ∀ a b z a' b' z', ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Between d a b z t → Between d a' b' z' t →
    d z z' ≤ (1-t) * d a a' + t * d b b'
  crossing : ∀ x y z w, ∀ t u δ : ℝ,
    0 < t → 0 < u → -(t^2+u^2) < δ → δ < t^2+u^2 → ∀ p p' m m',
    t * d x y + u * d z w ≤
    max
      (t * (d x p + d y p') + u * (d z p + d w p') + Real.sqrt (t^2+u^2+δ) * d p p')
      (t * (d x m + d y m') + u * (d w m + d z m') + Real.sqrt (t^2+u^2-δ) * d m m')
public structure Family where
  good : ∀ {I : Type} [Fintype I] [Nonempty I], Distance I → Prop
  closed : ∀ (I : Type) [Fintype I] [Nonempty I], IsClosed {d : Distance I | good d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J}, good d → ∀ f : I → J, good (d.pull f)
  smul : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ s : ℝ, 0 < s → good (s • d)
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d →
    ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), good d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
  laws : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I}, good d → WireLaws d
public structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t
public class MetricResults : Prop where
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

-- Tensor.Diagonal.DSLLogic
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
theorem Makes.iUnion [Finite I] {D : I → Signals σ} (h : ∀ i, Makes w S k (D i)) :
    Makes w S (Nat.card I * k) (⋃ i, D i) := by
  let := Fintype.ofFinite I
  have aux (a : Finset I) : Makes w S (a.card * k) (⋃ i ∈ a, D i) := by
    induction a using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      exact Makes.stop (Set.empty_subset _)
    | @insert i a hi ih =>
      rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      simpa using (h i).union ih
  simpa [Nat.card_eq_fintype_card] using aux Finset.univ
theorem Makes.range [Finite I] {a : I → σ → Bool} (h : ∀ i, Bit w S k (a i)) :
    Makes w S (Nat.card I * k) (Set.range a) := by
  simpa only [Set.iUnion_singleton_eq_range] using Makes.iUnion h
theorem Codec.Easy.make {c : Codec α} {x : σ → α} (h : c.Easy w S k x) :
    Makes w S (c.len * k) (c.ofFn x) :=
  Makes.range h
theorem Makes.gateFin {D : Signals σ} (h : Makes w S k D) {n : ℕ} (hn : n ≤ max 4 w)
    (a : Fin n → σ → Bool) (ha : ∀ i, a i ∈ D) (f : (Fin n → Bool) → Bool) :
    Bit w S (k+1) (fun s => f (a · s)) :=
  h.trans (.step hn a (fun i => .inl (ha i)) f
    (.stop (Set.singleton_subset_iff.mpr (.inl (Set.mem_insert ..)))))
namespace Bit
theorem gate [Finite I] {a : I → σ → Bool}
    (h : ∀ i, Bit w S k (a i)) (hw : Nat.card I ≤ max 4 w) (f : (I → Bool) → Bool) :
    Bit w S (Nat.card I * k + 1) (fun s => f (a · s)) := by
  let e := Finite.equivFin I
  simpa using (Makes.range h).gateFin hw (fun i => a (e.symm i))
    (fun i => ⟨_, rfl⟩) (fun u => f fun i => u (e i))
variable {a b c : σ → Bool}
theorem map (h : Bit w S k a) (f : Bool → Bool) :
    Bit w S (k+1) (fun s => f (a s)) :=
  Makes.gateFin h (n:=1) (by omega) (fun _ => a) (by simp) (fun x => f (x 0))
theorem map₂ (h : Bit w S k a) (g : Bit w S l b) (f : Bool → Bool → Bool) :
    Bit w S (k+l+1) (fun s => f (a s) (b s)) :=
  (Makes.union h g).gateFin (n:=2) (by omega) ![a, b]
    (by simp [Fin.forall_fin_two]) (fun x => f (x 0) (x 1))
theorem map₃ (h : Bit w S k a) (g : Bit w S l b) (i : Bit w S m c)
    (f : Bool → Bool → Bool → Bool) :
    Bit w S (k+l+m+1) (fun s => f (a s) (b s) (c s)) :=
  ((Makes.union h g).union i).gateFin (n:=3) (by omega) ![a, b, c]
    (by simp [Fin.forall_fin_succ]) (fun x => f (x 0) (x 1) (x 2))
theorem not (h : Bit w S k a) : Bit w S (k+1) (fun s => !(a s)) := h.map _
theorem and (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s && b s) := h.map₂ g _
theorem or (h : Bit w S k a) (g : Bit w S l b) :
    Bit w S (k+l+1) (fun s => a s || b s) := h.map₂ g _
theorem eq (h : Bit w S k a) (g : Bit w S l b) :
    Test w S (k+l+1) (fun s => a s = b s) :=
  (h.map₂ g (· == ·)).test.congr (by simp)
end Bit
namespace Test
variable {P Q : σ → Prop}
theorem map (h : Test w S k P) (f : Prop → Prop) : Test w S (k+1) (fun s => f (P s)) :=
  (h.bit.map (fun b => decide (f (b = true)))).test.congr (by simp)
theorem map₂ (h : Test w S k P) (g : Test w S l Q) (f : Prop → Prop → Prop) :
    Test w S (k+l+1) (fun s => f (P s) (Q s)) :=
  (h.bit.map₂ g.bit (fun b c => decide (f (b = true) (c = true)))).test.congr (by simp)
theorem not (h : Test w S k P) : Test w S (k+1) (fun s => ¬ P s) := h.map _
theorem and (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∧ Q s) := h.map₂ g (· ∧ ·)
theorem or (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ∨ Q s) := h.map₂ g (· ∨ ·)
theorem imp (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s → Q s) := h.map₂ g (· → ·)
theorem iff (h : Test w S k P) (g : Test w S l Q) :
    Test w S (k+l+1) (fun s => P s ↔ Q s) := h.map₂ g (· ↔ ·)
theorem ball (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∀ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const True : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).and (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem bex (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∃ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const False : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).or (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega
theorem all [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∀ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using ball Finset.univ (fun i _ => h i)
theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∃ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)
end Test
public def Signals.pull (S : Signals σ) (f : τ → σ) : Signals τ :=
  (fun b => b ∘ f) '' S
theorem Signals.pull_insert (a : σ → Bool) (f : τ → σ) :
    Signals.pull (insert a S) f = insert (a ∘ f) (S.pull f) := Set.image_insert_eq
theorem Signals.available_pull (S : Signals σ) (f : τ → σ) :
    available (S.pull f) = (available S).pull f := by
  unfold pull available
  rw [Set.image_union, ← Set.range_comp]
  rfl
theorem Signals.pull_range (a : I → σ → Bool) (f : τ → σ) :
    Signals.pull (Set.range a) f = Set.range (fun i => a i ∘ f) := by
  unfold pull
  rw [← Set.range_comp]
  rfl
theorem Codec.pull_src (c : Codec σ) (f : τ → σ) :
    c.src.pull f = c.ofFn f := Signals.pull_range ..
theorem Makes.pull {D : Signals σ} (h : Makes w S k D) (f : τ → σ) :
    Makes w (S.pull f) k (D.pull f) := by
  induction h with
  | stop hd =>
    apply stop
    rw [Signals.available_pull]
    exact Set.image_mono hd
  | step hn a ha gate _ ih =>
    rw [Signals.pull_insert] at ih
    refine step hn (fun i => a i ∘ f) ?_ gate ih
    rw [Signals.available_pull]
    exact fun i => ⟨_, ha i, rfl⟩
theorem Bit.pull {b : σ → Bool} (h : Bit w S k b) (f : τ → σ) :
    Bit w (S.pull f) k (fun t => b (f t)) :=
  (Makes.pull h f).bit ⟨b, rfl, rfl⟩
theorem Test.pull {P : σ → Prop} (h : Test w S k P) (f : τ → σ) :
    Test w (S.pull f) k (fun t => P (f t)) := Bit.pull h f
theorem Digits.pull {z : σ → ℤ} (h : Digits w S k z) (f : τ → σ) :
    Digits w (S.pull f) k (fun t => z (f t)) :=
  fun i => (h i).pull f
theorem Codec.Easy.pull {c : Codec α} {x : σ → α} (h : c.Easy w S k x) (f : τ → σ) :
    c.Easy w (S.pull f) k (fun t => x (f t)) :=
  fun i => (h i).pull f
section Comp
variable {c : Codec τ} {y : σ → τ}
theorem Bit.comp {b : τ → Bool} (h : Bit w c.src k b) (g : c.Easy w S l y) :
    Bit w S (c.len*l + k) (fun s => b (y s)) := by
  have a := h.pull y
  rw [c.pull_src] at a
  exact a.after g.make
theorem Test.comp {P : τ → Prop} (h : Test w c.src k P) (g : c.Easy w S l y) :
    Test w S (c.len*l + k) (fun s => P (y s)) := Bit.comp h g
theorem Digits.comp {z : τ → ℤ} (h : Digits w c.src k z) (g : c.Easy w S l y) :
    Digits w S (c.len*l + k) (fun s => z (y s)) :=
  fun i => (h i).comp g
theorem Codec.Easy.comp {d : Codec α} {x : τ → α} (h : d.Easy w c.src k x)
    (g : c.Easy w S l y) :
    d.Easy w S (c.len*l + k) (fun s => x (y s)) :=
  fun i => (h i).comp g
end Comp
section CompWord
variable [Finite I] {u : σ → I → Bool}
theorem Bit.comp_word {b : (I → Bool) → Bool} (h : Bit w (coords I) k b) (g : ∀ i, Bit w S l (u · i)) :
    Bit w S (Nat.card I*l + k) (fun s => b (u s)) :=
  Bit.comp (c := Codec.word I) h g
theorem Test.comp_word {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S l (u · i)) :
    Test w S (Nat.card I*l + k) (fun s => P (u s)) :=
  Test.comp (c := Codec.word I) h g
theorem Test.rewire {P : (I → Bool) → Prop} (h : Test w (coords I) k P)
    (g : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => P (u s)) := by
  simpa using h.comp_word g
end CompWord
theorem Makes.extend {D : Signals σ} (h : Makes w S k D) {f : σ → τ}
    {T : Signals τ} (hs : S ⊆ T.pull f) :
    ∃ E : Signals τ, Makes w T k E ∧ D ⊆ E.pull f := by
  induction h generalizing T with
  | stop hd =>
    refine ⟨_, stop (Set.Subset.refl _), hd.trans ?_⟩
    rw [← Signals.available_pull]
    exact available_sup (hs.trans Set.subset_union_left)
  | step hn a ha gate _ ih =>
    have hex (i) : a i ∈ (available T).pull f := by
      rw [← Signals.available_pull]
      exact available_sup (hs.trans Set.subset_union_left) (ha i)
    choose b hb he using hex
    rw [← funext he] at ih
    obtain ⟨E, hE, hsub⟩ :=
      ih (T := insert (fun y => gate (b · y)) T)
        (by rw [Signals.pull_insert]; exact Set.insert_subset_insert hs)
    exact ⟨E, step hn b hb gate hE, hsub⟩
theorem Bit.extend {f : τ → σ} {b : τ → Bool} (h : Bit w (S.pull f) k b) :
    ∃ a, Bit w S k a ∧ ∀ t, a (f t) = b t := by
  obtain ⟨_, hE, hsub⟩ := Makes.extend h (Set.Subset.refl _)
  obtain ⟨a, ha, he⟩ := hsub (Set.mem_singleton b)
  exact ⟨a, hE.bit ha, congrFun he⟩
theorem Test.extend {f : τ → σ} {P : τ → Prop} (h : Test w (S.pull f) k P) :
    ∃ Q, Test w S k Q ∧ ∀ t, Q (f t) ↔ P t := by
  obtain ⟨_, ha, he⟩ := h.bit.extend
  exact ⟨_, ha.test, by simp [he]⟩
theorem coords_pull_val (c : Codec α) : (coords c.idx).pull c.val = c.src :=
  Signals.pull_range ..
theorem Bit.extend_src {c : Codec α} {b : α → Bool} (h : Bit w c.src k b) :
    ∃ a, Bit w (coords c.idx) k a ∧ ∀ x, a (c.val x) = b x :=
  Bit.extend (by rwa [coords_pull_val])
theorem Test.extend_src {c : Codec α} {P : α → Prop} (h : Test w c.src k P) :
    ∃ Q, Test w (coords c.idx) k Q ∧ ∀ x, Q (c.val x) ↔ P x :=
  Test.extend (by rwa [coords_pull_val])
theorem Bit.ite {P : σ → Prop} [DecidablePred P] {a b : σ → Bool}
    (h : Test w S k P) (g : Bit w S l a) (i : Bit w S m b) :
    Bit w S (k+l+m+1) (fun s => if P s then a s else b s) :=
  (h.bit.map₃ g i (fun d u v => if d then u else v)).congr (by simp)
theorem Test.ite {P : σ → Prop} [DecidablePred P] {A B : σ → Prop}
    (h : Test w S k P) (g : Test w S l A) (i : Test w S m B) :
    Test w S (k+l+m+1) (fun s => if P s then A s else B s) :=
  (Bit.ite h g.bit i.bit).test.congr (by intro s; by_cases t : P s <;> simp [t])
theorem Digits.ite {P : σ → Prop} [DecidablePred P] {x y : σ → ℤ}
    (h : Test w S k P) (g : Digits w S l x) (i : Digits w S m y) :
    Digits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Codec.Easy.ite {c : Codec α} {P : σ → Prop} [DecidablePred P] {x y : σ → α}
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])
theorem Bit.by_cases {P : σ → Prop} {a : σ → Bool}
    (h : Test w S k P)
    (yes : Bit w (S.pull Subtype.val) l (fun s : {s // P s} => a s.val))
    (no : Bit w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => a s.val)) :
    Bit w S (k+l+m+1) a := by
  obtain ⟨_, hy, hy'⟩ := yes.extend
  obtain ⟨_, hn, hn'⟩ := no.extend
  apply (ite h hy hn).congr
  intro s
  split
  · exact hy' ⟨_, by assumption⟩
  · exact hn' ⟨_, by assumption⟩
theorem Test.by_cases {P Q : σ → Prop}
    (h : Test w S k P)
    (yes : Test w (S.pull Subtype.val) l (fun s : {s // P s} => Q s.val))
    (no : Test w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => Q s.val)) :
    Test w S (k+l+m+1) Q :=
  Bit.by_cases h yes no
theorem Digits.by_cases {P : σ → Prop} {x : σ → ℤ}
    (h : Test w S k P)
    (yes : Digits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : Digits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    Digits w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
theorem Codec.Easy.by_cases {c : Codec α} {P : σ → Prop} {x : σ → α}
    (h : Test w S k P)
    (yes : c.Easy w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : c.Easy w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    c.Easy w S (k+l+m+1) x :=
  fun j => Bit.by_cases h (yes j) (no j)
section Cover
variable [Finite I] {P : I → σ → Prop}
theorem Bit.cover {a : σ → Bool}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Bit w (S.pull Subtype.val) l (fun s : {s // P i s} => a s.val)) :
    Bit w S (Nat.card I * (k+l+2)) a := by
  choose b hb he using fun i => (g i).extend
  apply test_bit_iff.mp
  apply (Test.ex (fun i => (h i).and (hb i).test)).congr
  intro s
  constructor
  · rintro ⟨i, hi, hi'⟩
    exact (he i ⟨s,hi⟩).symm.trans hi'
  · intro hs
    obtain ⟨i, hi⟩ := hall s
    exact ⟨i, hi, (he i ⟨s,hi⟩).trans hs⟩
theorem Test.cover {Q : σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Test w (S.pull Subtype.val) l (fun s : {s // P i s} => Q s.val)) :
    Test w S (Nat.card I * (k+l+2)) Q :=
  Bit.cover h hall g
theorem Digits.cover {x : σ → ℤ}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, Digits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    Digits w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
theorem Codec.Easy.cover {c : Codec α} {x : σ → α}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, c.Easy w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    c.Easy w S (Nat.card I * (k+l+2)) x :=
  fun j => Bit.cover h hall (fun i => g i j)
end Cover
namespace Codec
variable {c : Codec α} {d : Codec β} {x y : σ → α}
theorem Easy.eq (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S (c.len * (k+l+2)) (fun s => x s = y s) :=
  (Test.all (fun i => (h i).eq (g i))).congr
    (fun _ => ⟨fun ha => c.inj (funext ha), by simp +contextual⟩)
theorem Easy.eq_const (h : c.Easy w S k x) (a : α) :
    Test w S (c.len * (k+2)) (fun s => x s = a) :=
  h.eq (l:=0) (.const a)
theorem Easy.gate (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → Bool) :
    Bit w S (c.len*k+1) (fun s => f (x s)) := by
  let g := Function.extend c.val f (fun _ => false)
  exact (Bit.gate h hw g).congr (fun s => c.inj.extend_apply ..)
theorem Easy.gate_test (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (P : α → Prop) :
    Test w S (c.len*k+1) (fun s => P (x s)) :=
  h.gate hw (fun a => decide (P a))
theorem Easy.gate_digits (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℤ) :
    Digits w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => (f a).testBit j)
theorem Easy.gate_easy (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → β) :
    d.Easy w S (c.len*k+1) (fun s => f (x s)) :=
  fun j => h.gate hw (fun a => d.val (f a) j)
theorem fast_short (hw : c.len ≤ max 4 w) : c.Fast w (c.len+1) where
  len_le := by omega
  test := by
    have h := Bit.gate (I:=c.idx) (fun i => Bit.coord (k:=0) i) hw
      (fun u => decide (u ∈ Set.range c.val))
    exact (h.test.congr (by simp)).mono (by simp)
theorem Fast.test_exists (h : c.Fast w k) {R : α → Prop} (g : Test w c.src l R) :
    Test w (coords c.idx) (k+l+1) (fun u => ∃ a, c.val a = u ∧ R a) := by
  obtain ⟨Q,hQ,he⟩ := g.extend_src
  refine (h.test.and hQ).congr ?_
  rintro u
  constructor
  · rintro ⟨⟨a,rfl⟩,ha⟩
    exact ⟨a,rfl,(he a).mp ha⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨⟨a,rfl⟩,(he a).mpr ha⟩
theorem Fast.check (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S l (u · i)) :
    Test w S (c.len*l + k) (fun s => u s ∈ Set.range c.val) :=
  h.test.comp_word hu
theorem Fast.check_input (h : c.Fast w k) (u : σ → c.idx → Bool)
    (hu : ∀ i, Bit w S 0 (u · i)) :
    Test w S k (fun s => u s ∈ Set.range c.val) := by
  simpa using h.check u hu
@[simp] theorem len_word [Finite I] : (word I).len = Nat.card I := rfl
theorem fast_word (I : Type) [Finite I] : (word I).Fast w (Nat.card I) where
  len_le := le_rfl
  test := (Test.const True).congr (fun u => (iff_true_intro ⟨u,rfl⟩).symm)
@[simp] theorem len_bool : bool.len = 1 := by
  change Nat.card Unit = 1
  simp
theorem easy_bool_iff {a : σ → Bool} : bool.Easy w S k a ↔ Bit w S k a :=
  ⟨fun h => h (), fun h _ => h⟩
theorem fast_bool : bool.Fast w 1 where
  len_le := len_bool.le
  test := (Test.const True).congr
    (fun u => (iff_true_intro ⟨u (),funext (by rintro ⟨⟩; rfl)⟩).symm)
@[simp] theorem len_trivial [Subsingleton α] : (Codec.trivial α).len = 0 := by
  change Nat.card Empty = 0
  simp
theorem easy_trivial [Subsingleton α] : (Codec.trivial α).Easy w S k x := fun i => Empty.elim i
theorem fast_trivial (α : Type) [Subsingleton α] : (Codec.trivial α).Fast w 0 where
  len_le := len_trivial.le
  test := (Test.const (Nonempty α)).congr
    (fun _ => ⟨fun ⟨a⟩ => ⟨a,funext fun i => Empty.elim i⟩, fun ⟨a,_⟩ => ⟨a⟩⟩)
@[simp] theorem len_restrict (f : β → α) (hf) : (c.restrict f hf).len = c.len := rfl
@[simp] theorem len_equiv (e : β ≃ α) : (c.equiv e).len = c.len := rfl
@[simp] theorem len_subtype (p : α → Prop) : (c.subtype p).len = c.len := rfl
theorem easy_restrict_iff {f : β → α} {hf} {z : σ → β} :
    (c.restrict f hf).Easy w S k z ↔ c.Easy w S k (fun s => f (z s)) := Iff.rfl
theorem easy_equiv_iff {e : β ≃ α} {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k (fun s => e (z s)) := Iff.rfl
theorem easy_subtype_iff {p : α → Prop} {z : σ → {a // p a}} :
    (c.subtype p).Easy w S k z ↔ c.Easy w S k (fun s => (z s).val) := Iff.rfl
theorem Easy.val {p : α → Prop} {z : σ → {a // p a}} (h : (c.subtype p).Easy w S k z) :
    c.Easy w S k (fun s => (z s).val) := h
theorem Fast.restrict (h : c.Fast w k) {f : β → α} {hf : Function.Injective f}
    (g : Test w c.src l (fun x => x ∈ Set.range f)) :
    (c.restrict f hf).Fast w (k+l+1) where
  len_le := h.len_le.trans (by omega)
  test := (h.test_exists g).congr (fun _ =>
    ⟨by rintro ⟨_,ha,⟨b,rfl⟩⟩; exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨_,hb,⟨b,rfl⟩⟩⟩)
theorem Fast.equiv (h : c.Fast w k) (e : β ≃ α) : (c.equiv e).Fast w k where
  len_le := h.len_le
  test := h.test.congr (fun _ =>
    ⟨fun ⟨a,ha⟩ => by
      obtain ⟨b,rfl⟩ := e.surjective a
      exact ⟨b,ha⟩,
      fun ⟨b,hb⟩ => ⟨e b,hb⟩⟩)
theorem Fast.subtype (h : c.Fast w k) {p : α → Prop} (g : Test w c.src l p) :
    (c.subtype p).Fast w (k+l+1) :=
  h.restrict (g.congr (fun a => ⟨fun ha => ⟨⟨a,ha⟩,rfl⟩,
    by rintro ⟨b,rfl⟩; exact b.property⟩))
@[simp] theorem len_prod : (c.prod d).len = c.len + d.len := by
  change Nat.card (c.idx ⊕ d.idx) = _
  rw [Nat.card_sum]
  rfl
theorem easy_prod_iff {z : σ → α × β} :
    (c.prod d).Easy w S k z ↔
      c.Easy w S k (fun s => (z s).1) ∧ d.Easy w S k (fun s => (z s).2) :=
  ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,
    by
      rintro ⟨h,g⟩ (i|j)
      · exact h i
      · exact g j⟩
theorem Easy.fst {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    c.Easy w S k (fun s => (z s).1) := (easy_prod_iff.mp h).1
theorem Easy.snd {z : σ → α × β} (h : (c.prod d).Easy w S k z) :
    d.Easy w S k (fun s => (z s).2) := (easy_prod_iff.mp h).2
theorem Easy.prod {z : σ → β} (h : c.Easy w S k x) (g : d.Easy w S k z) :
    (c.prod d).Easy w S k (fun s => (x s, z s)) :=
  easy_prod_iff.mpr ⟨h,g⟩
theorem Fast.prod (h : c.Fast w k) (g : d.Fast w l) :
    (c.prod d).Fast w (k+l+1) where
  len_le := by rw [len_prod]; exact (Nat.add_le_add h.len_le g.len_le).trans (by omega)
  test := by
    apply ((h.check_input (fun u i => u (.inl i)) (fun _ => .coord _)).and
      (g.check_input (fun u j => u (.inr j)) (fun _ => .coord _))).congr
    intro u
    constructor
    · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
      refine ⟨(a,b), funext ?_⟩
      rintro (i|j)
      · exact congrFun ha i
      · exact congrFun hb j
    · rintro ⟨⟨a,b⟩,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
section Pi
variable {A : I → Type} {e : ∀ i, Codec (A i)}
@[simp] theorem len_pi [Fintype I] : (pi e).len = ∑ i, (e i).len := by
  change Nat.card (Σ i, (e i).idx) = _
  rw [Nat.card_sigma]
  rfl
variable [Finite I]
theorem easy_pi_iff {z : σ → ∀ i, A i} :
    (pi e).Easy w S k z ↔ ∀ i, (e i).Easy w S k (fun s => z s i) :=
  ⟨fun h i j => h ⟨i,j⟩, fun h ⟨i,j⟩ => h i j⟩
theorem Easy.apply {z : σ → ∀ i, A i} (h : (Codec.pi e).Easy w S k z) (i : I) :
    (e i).Easy w S k (fun s => z s i) := easy_pi_iff.mp h i
theorem Easy.pi {z : ∀ i, σ → A i} (h : ∀ i, (e i).Easy w S k (z i)) :
    (Codec.pi e).Easy w S k (fun s i => z i s) := easy_pi_iff.mpr h
theorem Fast.pi (h : ∀ i, (e i).Fast w k) :
    (Codec.pi e).Fast w (Nat.card I * (k+1)) where
  len_le := by
    let := Fintype.ofFinite I
    rw [len_pi]
    calc
      _ ≤ ∑ _ : I, (k+1) := Finset.sum_le_sum fun i _ => (h i).len_le.trans (by omega)
      _ = _ := by simp [Nat.card_eq_fintype_card]
  test := by
    apply (Test.all (fun i => (h i).check_input (fun u j => u ⟨i,j⟩)
      (fun _ => .coord _))).congr
    intro u
    constructor
    · intro ha
      choose a he using ha
      exact ⟨a, funext (fun ⟨i,j⟩ => congrFun (he i) j)⟩
    · rintro ⟨a,rfl⟩ i
      exact ⟨a i,rfl⟩
end Pi
@[simp] theorem len_option : c.option.len = 1 + c.len := by
  change Nat.card (Unit ⊕ c.idx) = _
  simp [Nat.card_sum, len]
theorem Easy.some (h : c.Easy w S k x) : c.option.Easy w S k (fun s => some (x s)) := by
  rintro (_|i)
  · exact Bit.const true
  · exact h i
theorem Easy.isSome {z : σ → Option α} (h : c.option.Easy w S k z) :
    Bit w S k (fun s => (z s).isSome) := h (.inl ())
theorem Easy.of_some (h : c.option.Easy w S k (fun s => Option.some (x s))) :
    c.Easy w S k x := fun i => h (.inr i)
theorem Easy.get {z : σ → Option α} (h : c.option.Easy w S k z)
    (g : ∀ s, (z s).isSome) :
    c.Easy w S k (fun s => (z s).get (g s)) :=
  of_some (h.congr (by simp))
theorem Fast.option (h : c.Fast w k) : c.option.Fast w (3*k+1) where
  len_le := by
    rw [len_option]
    have := h.len_le
    omega
  test := by
    let v (u : c.option.idx → Bool) (i : c.idx) := u (.inr i)
    have hv : ∀ i, Bit w (coords c.option.idx) 0 (v · i) := fun _ => Bit.coord _
    have yes := h.check_input v hv
    have no := Test.all (fun i => (hv i).eq (.const (k:=0) false))
    have b := Bit.coord (I:=c.option.idx) (w:=w) (k:=0) (.inl ())
    refine ((b.test.ite yes no).congr ?_).mono ?_
    · intro u
      constructor
      · intro hu
        split at hu
        · obtain ⟨a,ha⟩ := hu
          refine ⟨some a, funext ?_⟩
          rintro (_|i)
          · exact (by symm; assumption : true = u (.inl ()))
          · exact congrFun ha i
        · rename_i h0
          refine ⟨none, funext ?_⟩
          rintro (_|i)
          · exact (Bool.eq_false_iff.mpr h0).symm
          · exact (hu i).symm
      · rintro ⟨(_|a),rfl⟩
        · rw [if_neg (by intro h0; cases h0)]
          exact fun _ => rfl
        · rw [if_pos (by rfl)]
          exact ⟨a,rfl⟩
    · have : Nat.card c.idx ≤ k := h.len_le
      omega
@[simp] theorem len_sum : (c.sum d).len = (1 + c.len) + (1 + d.len) := by
  change Nat.card ((Unit ⊕ c.idx) ⊕ (Unit ⊕ d.idx)) = (1 + c.len) + (1 + d.len)
  simp [len, Nat.card_sum]
theorem Easy.inl (h : c.Easy w S k x) :
    (c.sum d).Easy w S k (fun s => Sum.inl (x s)) :=
  h.some.prod (.const none : d.option.Easy ..)
theorem Easy.inr {z : σ → β} (h : d.Easy w S k z) :
    (c.sum d).Easy w S k (fun s => Sum.inr (z s)) :=
  (.const none : c.option.Easy w S k _).prod h.some
namespace Easy
variable {z : σ → α ⊕ β}
theorem getLeft? (h : (c.sum d).Easy w S k z) :
    c.option.Easy w S k (fun s => (z s).getLeft?) :=
  ((easy_restrict_iff.mp h).fst).congr (by intro s; cases z s <;> rfl)
theorem getRight? (h : (c.sum d).Easy w S k z) :
    d.option.Easy w S k (fun s => (z s).getRight?) :=
  ((easy_restrict_iff.mp h).snd).congr (by intro s; cases z s <;> rfl)
theorem isLeft (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isLeft) :=
  h.getLeft?.isSome.congr (by intro s; cases z s <;> rfl)
theorem isRight (h : (c.sum d).Easy w S k z) :
    Bit w S k (fun s => (z s).isRight) :=
  h.getRight?.isSome.congr (by intro s; cases z s <;> rfl)
theorem getLeft (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isLeft) :
    c.Easy w S k (fun s => (z s).getLeft (g s)) :=
  of_some (h.getLeft?.congr (by simp))
theorem getRight (h : (c.sum d).Easy w S k z) (g : ∀ s, (z s).isRight) :
    d.Easy w S k (fun s => (z s).getRight (g s)) :=
  of_some (h.getRight?.congr (by simp))
end Easy
theorem Fast.sum (h : c.Fast w k) (g : d.Fast w l) :
    (c.sum d).Fast w (3*(k+l)+5) := by
  refine ((h.option.prod g.option).restrict (l:=1) ?_).mono (by omega)
  have hd := Easy.id (w:=w) (k:=0) (c.option.prod d.option)
  refine ((hd.fst.isSome.map₂ hd.snd.isSome (· != ·)).test).congr ?_
  rintro ⟨(_|a),(_|b)⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
  · exact iff_of_true rfl ⟨.inr b,rfl⟩
  · exact iff_of_true rfl ⟨.inl a,rfl⟩
  · exact iff_of_false (by intro h'; cases h') (by rintro ⟨(_|_),he⟩ <;> cases he)
end Codec
section Lookup
variable [Finite I] {c : Codec I} {i : σ → I}
theorem Bit.lookup {a : I → σ → Bool}
    (hi : c.Easy w S k i) (h : ∀ j, Bit w S l (a j)) :
    Bit w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  cover hi.eq_const (fun s => ⟨_, rfl⟩)
    (fun j => ((h j).pull Subtype.val).congr (fun s => by rw [s.property]))
theorem Test.lookup {p : I → σ → Prop}
    (hi : c.Easy w S k i) (h : ∀ j, Test w S l (p j)) :
    Test w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => p (i s) s) :=
  Bit.lookup hi h
theorem Digits.lookup {a : I → σ → ℤ}
    (hi : c.Easy w S k i) (h : ∀ j, Digits w S l (a j)) :
    Digits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
theorem Codec.Easy.lookup {d : Codec α} {a : I → σ → α}
    (hi : c.Easy w S k i) (h : ∀ j, d.Easy w S l (a j)) :
    d.Easy w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  fun n => Bit.lookup hi (fun j => h j n)
end Lookup
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Near
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public def Near (ε x y : ℝ) : Prop :=
  ∃ z : ℤ, |x - y - modulus*z| ≤ ε
public def err (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹
theorem err_pos (n : ℕ) : 0 < err n := by
  exact inv_pos.mpr (pow_pos (by norm_num) _)
theorem err_nonneg (n : ℕ) : 0 ≤ err n := (err_pos n).le
@[simp] theorem err_zero : err 0 = 1 := by simp [err]
theorem err_strictAnti : StrictAnti err := by
  intro m n h
  exact inv_strictAnti₀ (pow_pos (by norm_num) _) (pow_lt_pow_right₀ (by norm_num) h)
theorem err_anti : Antitone err := err_strictAnti.antitone
theorem two_pow_mul_err_add (m n : ℕ) : 2^m * err (m + n) = err n := by
  rw [err, pow_add, mul_inv, ← mul_assoc, mul_inv_cancel₀, one_mul]
  · rfl
  · exact pow_ne_zero _ (by norm_num)
theorem mul_err_budget {n m k c : ℕ}
    (hc : c ≤ 2^k) (hcost : k + m ≤ n) : c * err n ≤ err m :=
  (mul_le_mul (by exact_mod_cast hc) (err_anti hcost) (err_nonneg _) (pow_nonneg (by norm_num) _)).trans
    (two_pow_mul_err_add k m).le
namespace Near
variable {ε δ x y z : ℝ}
theorem of_abs (h : |x - y| ≤ ε) : Near ε x y :=
  ⟨0, by simpa using h⟩
theorem refl (x : ℝ) : Near 0 x x :=
  of_abs (by simp)
theorem mono (h : Near ε x y) (he : ε ≤ δ) : Near δ x y :=
  ⟨h.choose, h.choose_spec.trans he⟩
theorem relax {n m : ℕ} (h : Near (err n) x y) (hm : m ≤ n) : Near (err m) x y :=
  h.mono (err_anti hm)
theorem symm (h : Near ε x y) : Near ε y x := by
  obtain ⟨i,hi⟩ := h
  refine ⟨-i, ?_⟩
  rw [Int.cast_neg, show y-x-modulus* -(i:ℝ) = -(x-y-modulus*i) by ring, abs_neg]
  exact hi
theorem trans (h : Near ε x y) (j : Near δ y z) : Near (ε + δ) x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x-z-modulus*((a:ℝ)+b) = (x-y-modulus*a)+(y-z-modulus*b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
theorem trans_budget {m n k : ℕ} (h : Near (err m) x y) (j : Near (err n) y z)
    (hm : k < m) (hn : k < n) : Near (err k) x z := by
  refine ((h.relax hm).trans (j.relax hn)).mono ?_
  simpa [two_mul, Nat.add_comm 1 k] using (two_pow_mul_err_add 1 k).le
theorem add {x' y' : ℝ} (h : Near ε x y) (j : Near δ x' y') :
    Near (ε + δ) (x + x') (y + y') := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x+x'-(y+y')-modulus*((a:ℝ)+b) = (x-y-modulus*a)+(x'-y'-modulus*b) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha hb)
variable {ι : Type*} {s : Finset ι} {e f g : ι → ℝ}
theorem sum (h : ∀ i ∈ s, Near (e i) (f i) (g i)) :
    Near (∑ i ∈ s, e i) (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Near.refl 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem sum_budget {n m k : ℕ} (h : ∀ i ∈ s, Near (err n) (f i) (g i))
    (hcard : s.card ≤ 2^k) (hcost : k + m ≤ n) :
    Near (err m) (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  (Near.sum h).mono (by simpa using mul_err_budget hcard hcost)
theorem diag (h : Near ε x y) (hd : x = 1 + y) : 1 ≤ ε := by
  obtain ⟨i, hi⟩ := h
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - modulus*i| from le_trans (by exact_mod_cast j) hi
  rw [le_abs]
  have h : (2:ℤ) ≤ modulus := by exact_mod_cast two_le_modulus
  rcases le_or_gt i 0 with hi|hi
  · left; linarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ modulus by omega) hi]
  · right; linarith [mul_le_mul_of_nonneg_left (show 1 ≤ i by omega)
      (show (0:ℤ) ≤ modulus by omega)]
end Near
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Disk
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
variable {V : Type}
public abbrev Plane := ℚ × ℚ
public def wedge (x y : Plane) : ℚ := x.1 * y.2 - x.2 * y.1
public def area : List Plane → ℚ
  | [] => 0
  | p :: l => area l + wedge p l.sum
public def vertexArea (u : Dart V → Plane) (v : V) : ℚ :=
  area [u (v,0), u (v,1), u (v,2), u (v,3)]
public def totalArea (u : Dart V → Plane) : ℚ := ∑ᶠ v, vertexArea u v
public structure Flow {A : Type} [AddCommGroup A]
    (G : Map V) (boundary : List (Dart V)) (u : Dart V → A) : Prop where
  sum (v : V) : ∑ p, u (v,p) = 0
  neg (d : Dart V) (hd : d ∉ boundary) : u (G.flip d) = - u d
public def Disk (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ u : Dart V → Plane, G.Flow boundary u → totalArea u = area (boundary.map u)
public def OpenLift (G : Map V) (boundary : List (Dart V)) : Prop :=
  ∀ l : List Plane, l.length = boundary.length → l.sum = 0 →
    ∃ u, G.Flow boundary u ∧ boundary.map u = l ∧ totalArea u = area l
public def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0
public structure Panel (G : Map V) {b : ℕ} (terminal : V → Option (Fin b)) : Prop where
  preconn : G.Preconn
  each (i : Fin b) : ∃! v, terminal v = some i
  stub (v : V) : terminal v ≠ none → G.flip (v,0) = (v,0)
  disk_of (r : Fin b → V) (hr : ∀ i, terminal (r i) = some i) :
    G.Disk (List.ofFn fun i => (r i,0))
namespace Panel
variable {G : Map V} {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal)
public def root (i : Fin b) : V := (h.each i).exists.choose
theorem terminal_root (i : Fin b) : terminal (h.root i) = some i :=
  (h.each i).exists.choose_spec
theorem eq_root {v : V} {i : Fin b} (hv : terminal v = some i) : v = h.root i :=
  (h.each i).unique hv (h.terminal_root i)
theorem root_injective : Function.Injective h.root :=
  fun i j e => Option.some.inj (by rw [← h.terminal_root, ← h.terminal_root, e])
@[simp] theorem flip_root (i : Fin b) : G.flip (h.root i,0) = (h.root i,0) :=
  h.stub _ (by simp [h.terminal_root])
theorem disk : G.Disk (List.ofFn fun i => (h.root i,0)) :=
  h.disk_of _ h.terminal_root
end Panel
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

-- Tensor.Diagonal.GrammarSocket
section
section
noncomputable section
namespace Multiset
variable {I J X Y : Type*}
public def tab [Finite I] (f : I → X) : Multiset X :=
  let _ := Fintype.ofFinite I
  Finset.univ.val.map f
theorem tab_def [Fintype I] (f : I → X) : tab f = Finset.univ.val.map f := by
  rw [tab]
  congr!
theorem tab_eq_sum [Fintype I] (f : I → X) : tab f = ∑ i, ({f i} : Multiset X) := by
  rw [tab_def, Finset.sum_eq_multiset_sum]
  symm
  convert sum_map_singleton (Finset.univ.val.map f) using 1
  rw [map_map]; rfl
theorem prod_tab [Fintype I] [CommMonoid X] (f : I → X) : (tab f).prod = ∏ i, f i := by
  rw [tab_def]; rfl
theorem sum_tab [Fintype I] [AddCommMonoid X] (f : I → X) : (tab f).sum = ∑ i, f i := by
  rw [tab_def]; rfl
theorem bind_tab [Fintype I] (f : I → X) (g : X → Multiset Y) :
    (tab f).bind g = ∑ i, g (f i) := by
  rw [tab_def, bind_map]; rfl
variable [Finite I] [Finite J]
@[simp]
theorem map_tab (f : I → X) (g : X → Y) : (tab f).map g = tab (fun i => g (f i)) :=
  map_map ..
@[simp]
theorem mem_tab {f : I → X} {x : X} : x ∈ tab f ↔ ∃ i, f i = x := by
  simp [tab]
@[simp]
theorem card_tab (f : I → X) : card (tab f) = Nat.card I := by
  let := Fintype.ofFinite I
  simp [tab_def, Nat.card_eq_fintype_card]
theorem nodup_tab {f : I → X} : Nodup (tab f) ↔ Function.Injective f := by
  let := Fintype.ofFinite I
  simp [tab_def, nodup_map_iff_inj_on Finset.univ.nodup, Function.Injective]
theorem count_tab [DecidableEq X] (f : I → X) (x : X) :
    count x (tab f) = Nat.card {i // f i = x} := by
  let := Fintype.ofFinite I
  simp [tab_def, count_map, Nat.card_eq_fintype_card, Fintype.card_subtype, eq_comm (a := x)]
  rfl
theorem tab_reindex (e : I ≃ J) (g : J → X) : tab (fun i => g (e i)) = tab g := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, tab_eq_sum]
  exact e.sum_comp (fun j => {g j})
theorem tab_eq_iff {f : I → X} {g : J → X} :
    tab f = tab g ↔ ∃ e : I ≃ J, ∀ i, f i = g (e i) := by
  constructor
  · intro h
    classical
    have hall (x : X) : Nat.card {i // f i = x} = Nat.card {j // g j = x} := by
      rw [← count_tab, ← count_tab, h]
    let E (x : X) := Classical.choice (Finite.card_eq.mp (hall x))
    exact ⟨Equiv.ofFiberEquiv E, fun i => (Equiv.ofFiberEquiv_map E i).symm⟩
  · rintro ⟨e, h⟩
    rw [funext h, tab_reindex]
universe u
theorem exists_tab {Z : Type u} (m : Multiset Z) :
    ∃ (I : Type u) (_ : Fintype I) (f : I → Z), tab f = m := by
  classical
  refine ⟨m, inferInstance, (fun a => ↑a), ?_⟩
  rw [tab_def]
  exact m.map_univ_coe
theorem exists_tab_of_map_eq {p : Y → X} {m : Multiset Y} {f : I → X}
    (h : m.map p = tab f) :
    ∃ g : I → Y, tab g = m ∧ ∀ i, p (g i) = f i := by
  obtain ⟨J, _, g, rfl⟩ := exists_tab m
  rw [map_tab] at h
  obtain ⟨e,he⟩ := tab_eq_iff.mp h.symm
  exact ⟨(g <| e ·), tab_reindex .., fun i => (he i).symm⟩
theorem tab_ext {f : I → X} (hf : Function.Injective f) {p : Y → X}
    {g k : I → Y} (hg : ∀ i, p (g i) = f i) (hk : ∀ i, p (k i) = f i)
    (h : tab g = tab k) : g = k := by
  obtain ⟨e,he⟩ := tab_eq_iff.mp h
  funext i
  have : e i = i := hf <| by rw [← hk, ← he, hg]
  rw [he, this]
theorem tab_sigma {K : I → Type*} [∀ i, Finite (K i)] (f : Sigma K → X) :
    tab f = (tab fun i => tab fun j => f ⟨i,j⟩).sum := by
  let := Fintype.ofFinite I
  let (i : I) := Fintype.ofFinite (K i)
  rw [tab_eq_sum, sum_tab, Fintype.sum_sigma]
  simp_rw [tab_eq_sum]
theorem tab_prod (f : I × J → X) :
    tab f = (tab fun i => tab fun j => f (i,j)).sum := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  rw [tab_eq_sum, sum_tab, Fintype.sum_prod_type]
  simp_rw [tab_eq_sum]
theorem filter_tab (p : X → Prop) [DecidablePred p] (f : I → X) :
    (tab f).filter p = tab (fun i : {i // p (f i)} => f i) := by
  let := Fintype.ofFinite I
  rw [tab_def, tab_def, filter_map]
  exact (Finset.univ_val_map_subtype_restrict f (p ∘ f)).symm
theorem tab_involutive {s : X → X} (hs : Function.Involutive s) {f : I → X}
    (h : tab f = tab (s ∘ f)) :
    ∃ g : I → I, Function.Involutive g ∧ ∀ i, f (g i) = s (f i) := by
  classical
  have hc (x : X) : Nat.card {i // f i = x} = Nat.card {i // f i = s x} := by
    rw [← count_tab f (s x), h, count_tab]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun _ => hs.injective.eq_iff.symm))
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaCongrRight fun x => Finite.equivFin {i // f i = x})
  have fst (i : I) : (e i).1 = f i := rfl
  let flip (p : (x : X) × Fin (Nat.card {i // f i = x})) :
      (x : X) × Fin (Nat.card {i // f i = x}) := ⟨s p.1, Fin.cast (hc _) p.2⟩
  have flip2 : Function.Involutive flip := by
    intro p
    apply Sigma.ext (hs p.1)
    exact (Fin.heq_ext_iff (congrArg (fun x => Nat.card {i // f i = x}) (hs p.1))).mpr rfl
  refine ⟨(e.symm <| flip <| e ·), ?_, fun i => ?_⟩
  · simp [Function.Involutive, flip2 _]
  · rw [← fst, Equiv.apply_symm_apply]
    rfl
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public abbrev Socket (K : Type*) := K × K
variable {K K' X : Type*} {V W : Type}
public def InBal (s : Multiset (Socket K)) : Prop := s.map Prod.swap = s
public def sockets (sock : X → Port → Socket K) (m : Multiset X) : Multiset (Socket K) :=
  m.bind fun x => Multiset.tab (sock x)
public def Bal (sock : X → Port → Socket K) (m : Multiset X) : Prop :=
  InBal (sockets sock m)
public abbrev onPorts (sock : X → Port → K) (f : V → X) (d : Dart V) : K :=
  sock (f d.1) d.2
public def Map.Match (G : Map V) (s : Dart V → Socket K) : Prop :=
  ∀ d, s (G.flip d) = (s d).swap
@[simp] theorem inBal_zero : InBal (0 : Multiset (Socket K)) := rfl
theorem InBal.add {s t : Multiset (Socket K)} (hs : InBal s) (ht : InBal t) :
    InBal (s + t) := by rw [InBal, Multiset.map_add, hs, ht]
theorem InBal.map {s : Multiset (Socket K)} (hs : InBal s)
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap) :
    InBal (s.map f) := by
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map, hs]
theorem inBal_map {s : Multiset (Socket K)}
    (f : Socket K → Socket K') (hf : ∀ k, f (Prod.swap k) = (f k).swap)
    (hi : Function.Injective f) :
    InBal (s.map f) ↔ InBal s := by
  refine ⟨fun h => ?_, fun h => h.map f hf⟩
  have : Prod.swap ∘ f = f ∘ Prod.swap := funext fun k => (hf k).symm
  rw [InBal, Multiset.map_map, this, ← Multiset.map_map] at h
  exact Multiset.map_injective hi h
theorem InBal.filter {s : Multiset (Socket K)} (hs : InBal s)
    (p : Socket K → Prop) [DecidablePred p] (hp : ∀ k, p k.swap ↔ p k) :
    InBal (s.filter p) := by
  rw [InBal]
  symm
  calc s.filter p
    _ = (s.map Prod.swap).filter p := by rw [hs]
    _ = _ := by
      rw [Multiset.filter_map]
      exact congrArg _ (Multiset.filter_congr (p := p ∘ Prod.swap) (q := p) (fun k _ => hp k))
theorem inBal_count [DecidableEq K] {s : Multiset (Socket K)} :
    InBal s ↔ ∀ k, s.count k.swap = s.count k := by
  rw [InBal, Multiset.ext]
  have H (k : Socket K) := Multiset.count_map_eq_count' Prod.swap s Prod.swap_injective k.swap
  simp only [Prod.swap_swap] at H
  simp_rw [H]
theorem inBal_tab {I : Type*} [Finite I] (p : I → Socket K) :
    InBal (Multiset.tab p) ↔ ∃ g : I → I, Function.Involutive g ∧
      ∀ i, p (g i) = (p i).swap := by
  rw [InBal, Multiset.map_tab]
  refine ⟨fun h => Multiset.tab_involutive Prod.swap_swap h.symm, ?_⟩
  rintro ⟨g,hg,h⟩
  exact Multiset.tab_eq_iff.mpr ⟨hg.toPerm, fun i => (h i).symm⟩
theorem sockets_tab [Finite V] (sock : X → Port → Socket K) (f : V → X) :
    sockets sock (Multiset.tab f) = Multiset.tab (onPorts sock f) := by
  rw [sockets, Multiset.bind, Multiset.map_tab, Multiset.tab_prod (onPorts sock f)]
  rfl
theorem bal_tab [Finite V] {sock : X → Port → Socket K} {f : V → X} :
    Bal sock (Multiset.tab f) ↔ ∃ G : Map V, G.Match (onPorts sock f) := by
  rw [Bal, sockets_tab, inBal_tab]
  exact ⟨fun ⟨g,hg,h⟩ => ⟨⟨g,hg⟩, h⟩, fun ⟨G,h⟩ => ⟨_, G.involutive, h⟩⟩
theorem Map.Match.unique {s : Dart V → Socket K} {G H : Map V}
    (hG : G.Match s) (hH : H.Match s) (hi : Function.Injective s) : G = H := by
  apply Map.ext; funext d
  exact hi ((hG d).trans (hH d).symm)
theorem Map.Match.rename {s : Dart V → Socket K} {G : Map V}
    (h : G.Match s) (e : V ≃ W) :
    (G.rename e).Match (s ∘ onDart e.symm) := by
  intro d
  simpa [Map.rename_flip, onDart] using h (onDart e.symm d)
variable {A : Type}
public def Env.sock (e : Env A) (i : Port) : Socket (Dart A) := ((e.self,i), e.nbr i)
theorem Map.match_env {G : Map V} {e : V → Env A} :
    G.Match (onPorts Env.sock e) ↔ ∀ v, e v = G.env (fun u => (e u).self) v := by
  constructor
  · intro h v
    apply Env.ext
    · rfl
    exact funext fun i => congrArg Prod.fst (h (v,i)).symm
  · intro h d
    dsimp only [onPorts]
    conv_lhs => rw [h]
    conv_rhs => rw [h d.1]
    simp [Env.sock]
theorem Map.match_env_of (G : Map V) (f : V → A) :
    G.Match (onPorts Env.sock (G.env f)) :=
  match_env.mpr fun _ => rfl
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.PatchLocal
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public structure LocalRule where
  state : Type
  [finite : Finite state]
  msg : state → Port → ℕ × ℕ
  wt : state → ℤ
public noncomputable instance _inst_7131_finite_1 : ∀ (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule), Finite.{1} self.state := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LocalRule.finite
public structure LocalRule.Small (r : LocalRule) (w : ℕ) : Prop where
  card : Nat.card r.state ≤ 2^w
  fst (s : r.state) (p : Port) : (r.msg s p).1 < 2^w
  snd (s : r.state) (p : Port) : (r.msg s p).2 < 2^w
  wt (s : r.state) : |r.wt s| ≤ 1
theorem LocalRule.Small.mono {r : LocalRule} {w w' : ℕ}
    (h : r.Small w) (hw : w ≤ w') : r.Small w' :=
  let hle := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  ⟨h.card.trans hle,
   fun s p => (h.fst s p).trans_le hle, fun s p => (h.snd s p).trans_le hle, h.wt⟩
variable {V I : Type}
public def LocalRule.messages (r : V → LocalRule) (s : ∀ v, (r v).state) (d : Dart V) : ℕ × ℕ :=
  (r d.1).msg (s d.1) d.2
theorem LocalRule.card_states [Finite V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) :
    Nat.card (∀ v, (r v).state) ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  rw [Nat.card_pi, pow_mul, Nat.card_eq_fintype_card (α := V),
    ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun v _ => (hr v).card
theorem LocalRule.abs_prod_wt [Fintype V] {r : V → LocalRule}
    {w : ℕ} (hr : ∀ v, (r v).Small w) (s : ∀ v, (r v).state) :
    |∏ v, (r v).wt (s v)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun v _ => (hr v).wt _)
namespace Map
variable (G : Map V) (r : V → LocalRule) (leg : I → Dart V) (x : I → ℕ × ℕ)
public structure Matched (m : Dart V → ℕ × ℕ) : Prop where
  flip (d : Dart V) (hd : d ∉ Set.range leg) : m (G.flip d) = (m d).swap
  leg (i : I) : m (leg i) = x i
open Classical in
public def partition : ℤ :=
  ∑ᶠ s : ∀ v, (r v).state,
    if G.Matched leg x (LocalRule.messages r s) then ∏ᶠ v, (r v).wt (s v)
    else 0
open Classical in
theorem partition_eq [Fintype V] [Fintype (∀ v, (r v).state)] :
    G.partition r leg x =
      ∑ s : ∀ v, (r v).state,
        if G.Matched leg x (LocalRule.messages r s) then ∏ v, (r v).wt (s v)
        else 0 := by
  simp only [partition, finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype]
theorem abs_partition_le [Finite V] {w : ℕ} (hr : ∀ v, (r v).Small w) :
    |G.partition r leg x| ≤ 2^(w * Nat.card V) := by
  let := Fintype.ofFinite V
  let := Fintype.ofFinite (∀ v, (r v).state)
  rw [partition_eq]
  calc
    _ ≤ ∑ _s : ∀ v, (r v).state, (1:ℤ) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun s _ => ?_)
      split
      · exact LocalRule.abs_prod_wt hr s
      · simp
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_univ, Fintype.card_eq_nat_card]
      exact_mod_cast LocalRule.card_states hr
end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorSpec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Function
namespace Map
variable {I V : Type}
open Classical in
public def arcs (G : Map V) (p : V → I) (s : Finset I) : Finset (I × I) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2
@[simp] theorem mem_arcs (G : Map V) (p : V → I) (s : Finset I) (z : I × I) :
    z ∈ G.arcs p s ↔ z.1 ∈ s ∧ z.2 ∈ s ∧ z.1 ≠ z.2 ∧
      ∃ d, p d.1 = z.1 ∧ p (G.flip d).1 = z.2 := by
  simp [arcs, and_assoc]
public def Sparse (G : Map V) (k : ℕ) : Prop :=
  ∀ {I : Type} [Finite I] (p : V → I), G.Part p → ∀ s,
    (G.arcs p s).card ≤ 200 * (s.card + k)
public def cross (G : Map V) (p : V → I) : ℕ :=
  Nat.card {d : Dart V // p d.1 ≠ p (G.flip d).1}
theorem card_range_le_cross_add_one (G : Map V) [Finite V] (h : G.Preconn)
    (p : V → I) : Nat.card (Set.range p) ≤ G.cross p + 1 := by
  cases isEmpty_or_nonempty V
  · exact (Nat.card_le_card_of_surjective (Set.rangeFactorization p)
      Set.rangeFactorization_surjective).trans (by simp)
  let x : V := Classical.arbitrary V
  let f (d : Option {d : Dart V // p d.1 ≠ p (G.flip d).1}) : Set.range p :=
    Set.rangeFactorization p (d.elim x fun d => d.val.1)
  have sur : Surjective f := by
    rintro ⟨_, y, rfl⟩
    apply (h x y).induct (P := fun z => ∃ d, f d = Set.rangeFactorization p z) ⟨none, rfl⟩
    rintro v i ⟨d, hd⟩
    by_cases hc : p v = p (G.flip (v, i)).1
    · exact ⟨d, hd.trans (Subtype.ext hc)⟩
    · exact ⟨some ⟨G.flip (v, i), by simpa using Ne.symm hc⟩, rfl⟩
  simpa [cross] using Nat.card_le_card_of_surjective f sur
end Map
public structure Cut {V I : Type} (G : Map V) (name key : V → I) (a K : ℕ) : Prop where
  part : G.Part key
  leader : ∀ v, ∃ w, key w = key v ∧ name w = key v
  small : ∀ i, Nat.card {v // key v = i} ≤ K
  bound : ∀ k, G.Sparse k → a * G.cross key ≤ Nat.card V + K * k
public structure SepScheme (M a K : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  test : Env (Fin M × alphabet) → Prop
  key : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun v => (n v, c v)) v)
  cut {V : Type} [Finite V] (G : Map V) (n : V → Fin M) (hn : Injective n)
    (c : V → alphabet) (hc : ∀ v, test (G.env (fun v => (n v, c v)) v)) :
    Cut G n (fun v => key (c v)) a K
public noncomputable instance _inst_b559_finite_1 : ∀ {M a K : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme M a K), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SepScheme.finite
public class HasSeparator : Prop where
  scheme (a : ℕ) : ∃ K e : ℕ, 0 < K ∧ ∀ M, ∃ S : SepScheme M a K,
    Nat.card S.alphabet ≤ (M + 2)^e
public structure NameScheme (M : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+2)^10
  test : Env alphabet → Bool → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn) :
    ∃! c, ∀ v, test (G.env c v) (root v)
  sound {V : Type} [Finite V] (G : Map V) (root : V → Bool) (hr : ∃! v, root v = true)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) :
    G.Preconn ∧ Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v)) (v : V) :
    ∃ w, root w = true
public noncomputable instance _inst_b559_finite_2 : ∀ {M : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme M), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.NameScheme.finite
public structure SumScheme (M B : ℕ) where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+B+2)^10
  test : Env alphabet → Bool → ℕ → Prop
  total : alphabet → ℕ
  valid {V : Type} [Finite V] (G : Map V) (root : V → Bool)
    (hm : Nat.card V ≤ M) (hr : ∃! v, root v = true) (hg : G.Preconn)
    (wt : V → ℕ) (hw : ∀ v, wt v ≤ B) :
    ∃! c, ∀ v, test (G.env c v) (root v) (wt v)
  sound {V : Type} [Fintype V] (G : Map V) (root : V → Bool)
    (hr : ∃! v, root v = true) (wt : V → ℕ)
    (c : V → alphabet) (hc : ∀ v, test (G.env c v) (root v) (wt v)) (v : V) :
    total (c v) = ∑ u, wt u
public noncomputable instance _inst_b559_finite_3 : ∀ {M B : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme M B), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.SumScheme.finite
public class HasNames : Prop where
  names (M : ℕ) : Nonempty (NameScheme M)
  sums (M B : ℕ) : Nonempty (SumScheme M B)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Soup
section
section
noncomputable section
namespace Multiset
variable {α : Type*}
public def encoderOfCardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    {m // P m} ↪ (Fin n → Option α) where
  toFun m i := m.val.toList[i.val]?
  inj' := by
    rintro ⟨m,hm⟩ ⟨m',hm'⟩ he
    apply Subtype.ext
    change m = m'
    suffices hl : m.toList = m'.toList by
      rw [← m.coe_toList, ← m'.coe_toList, hl]
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · exact congrFun he ⟨i, hi⟩
    · have := h m hm
      have := h m' hm'
      rw [List.getElem?_eq_none (by rw [length_toList]; omega),
          List.getElem?_eq_none (by rw [length_toList]; omega)]
variable [Finite α]
theorem finite_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Finite {m // P m} := Finite.of_injective _ (encoderOfCardBound n h).injective
theorem card_of_cardBound (n : ℕ) {P : Multiset α → Prop} (h : ∀ m, P m → m.card ≤ n) :
    Nat.card {m // P m} ≤ (Nat.card α + 1)^n := by
  refine (Nat.card_le_card_of_injective _ (encoderOfCardBound n h).injective).trans_eq ?_
  let := Fintype.ofFinite α
  rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_option]
end Multiset
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Soup (s : Scale) where
  Row : Type
  Coord : Type
  Key : Type
  [row_fin : Finite Row]
  [coord_fin : Finite Coord]
  [coord_ne : Nonempty Coord]
  [key_fin : Finite Key]
  charge : Row → Coord → ℤ
  extCharge : s.pid → Bool → Coord → ℤ
  threshold : Coord → Bool
  exp : Row → ℤ
  weight : Row → ℤ
  weight_bound : ∀ r, |weight r| ≤ 1
  cap : ℕ
  key : Row → Key
namespace Soup
public noncomputable instance _inst_edfd_row_fin_1 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Row := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.row_fin
public noncomputable instance _inst_edfd_coord_fin_2 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Coord := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_fin
public noncomputable instance _inst_edfd_coord_ne_3 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Nonempty.{1} self.Coord := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.coord_ne
public noncomputable instance _inst_edfd_key_fin_4 : ∀ {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup s), Finite.{1} self.Key := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Soup.key_fin
variable {s : Scale} (S : Soup s)
public def charges (m : Multiset S.Row) : S.Coord → ℤ :=
  (m.map S.charge).sum
public def exponent (m : Multiset S.Row) : ℤ := (m.map S.exp).sum
public def weights (m : Multiset S.Row) : ℤ := (m.map S.weight).prod
public structure Valid (x : s.Input) (m : Multiset S.Row) : Prop where
  size : m.card ≤ S.cap
  lo : -(s.D : ℤ) ≤ S.exponent m
  hi : S.exponent m ≤ 0
  charges : ∀ c, S.charges m c + ∑ p, S.extCharge p (x p) c ≤ (S.threshold c).toNat
public abbrev Config (x : s.Input) := {m // S.Valid x m}
public instance (x : s.Input) : Finite (S.Config x) :=
  Multiset.finite_of_cardBound S.cap (fun _ h => h.size)
public def term (m : Multiset S.Row) : ℝ :=
  cash (S.exponent m) * S.weights m
public def val (x : s.Input) : ℝ := ∑ᶠ m : S.Config x, S.term m.val
public def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0
open Classical in
public def group (m : Multiset S.Row) (k : S.Key) : Multiset S.Row :=
  m.filter (fun r => S.key r = k)
open Classical in
public def sparsity (m : Multiset S.Row) : ℕ :=
  ∑ᶠ k, ((if S.group m k = 0 then 0 else 1) +
    Nat.card {c // S.charges (S.group m k) c ≠ 0})
public structure SmallA : Prop where
  cap : S.cap ≤ s.N * s.B (peak + 10^20)
  sparse : ∀ x m, S.Valid x m → S.sparsity m ≤ s.N * s.B (peak-gap)
  group : ∀ x m, S.Valid x m → ∀ k, (S.group m k).card ≤ s.B (10^950)
public def SmallB : Prop := S.cap ≤ s.N * s.B (peak - gap/10)
theorem val_by_pin (x : s.Input) :
    S.val x = ∑ i : Fin (s.D+1), cash (-(i.val : ℤ)) * S.pinCounts x i.val := by
  let := Fintype.ofFinite (S.Config x)
  simp only [val, pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  have : ∃ i : Fin (s.D + 1), S.exponent m.val = -(i.val : ℤ) := by
    have h := m.property.hi
    have h' := m.property.lo
    exact ⟨⟨(- S.exponent m.val).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨i, hi⟩ := this
  symm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [if_pos hi, term, hi]
  · intro j _ hj
    rw [if_neg (by omega), Int.cast_zero, mul_zero]
end Soup
namespace Scale
variable (s : Scale)
public abbrev Pin := Fin (s.D+1)
public abbrev Cables := Fin s.L → Fin s.n → Bool
public def neighbor (p : s.pid) (i : Fin s.L) : s.pid :=
  fun j => if j = i then !(p j) else p j
theorem neighbor_neighbor (p : s.pid) (i : Fin s.L) :
    s.neighbor (s.neighbor p i) i = p := by
  funext j
  by_cases h : j = i <;> simp [neighbor, h]
public def Paired (c : s.pid → s.Cables) : Prop :=
  ∀ p i j, c p i j = c (s.neighbor p i) i j.rev
public abbrev Wiring := {c : s.pid → s.Cables // s.Paired c}
end Scale
public abbrev Host (s : Scale) := s.pid → Bool → s.Pin → s.Cables → ℤ
namespace Host
variable {s : Scale} (F : Host s)
public def pinCounts (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ c : s.Wiring, ∏ p, F p (x p) i (c.val p)
public def val (x : s.Input) : ℝ :=
  ∑ i : s.Pin, cash (-(i.val : ℤ)) * F.pinCounts x i
theorem val_eq_one_add (S : Soup s) (x : s.Input)
    (h : ∀ i, F.pinCounts x i = (if i.val = 0 then 1 else 0) + S.pinCounts x i.val) :
    F.val x = 1 + S.val x := by
  rw [val, S.val_by_pin]
  simp only [h, Int.cast_add, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single_of_mem (0 : s.Pin) (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    rw [if_neg (by exact fun e => hi (Fin.ext e)), Int.cast_zero, mul_zero]
end Host
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.DSLArithmetic
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open scoped Classical
variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}
public def lowBits (n : ℕ) (x : σ → ℤ) : Signals σ :=
  Set.range (fun i : Fin n => fun s => (x s).testBit i)
public def Low (w : ℕ) (S : Signals σ) (k n : ℕ) (x : σ → ℤ) : Prop :=
  Makes w S k (lowBits n x)
namespace Low
variable {x y : σ → ℤ}
theorem mono (h : Low w S k n x) (hk : k ≤ l) : Low w S l n x :=
  Makes.mono h hk
theorem more (h : Low w S k n x) {D : Signals σ} (hs : S ⊆ D) : Low w D k n x :=
  Makes.more h hs
theorem after (h : Low w S k n x) {T : Signals σ} (g : Makes w T l S) :
    Low w T (l+k) n x :=
  Makes.trans g h
theorem congr (h : Low w S k n x) (he : ∀ s, x s = y s) : Low w S k n y :=
  (funext he : x = y) ▸ h
theorem empty : Low w S k 0 x :=
  Makes.stop (by rintro _ ⟨i,_⟩; exact i.elim0)
theorem input (hx : lowBits n x ⊆ S) : Low w S k n x :=
  Makes.stop (hx.trans Set.subset_union_left)
theorem const (a : ℤ) : Low w S k n (fun _ => a) :=
  Makes.stop (by rintro _ ⟨i,rfl⟩; exact .inr ⟨_,rfl⟩)
theorem cut (h : Low w S k n x) (hle : m ≤ n) : Low w S k m x :=
  Makes.sub h (by rintro _ ⟨i,rfl⟩; exact ⟨i.castLE hle,rfl⟩)
theorem bit (h : Low w S k n x) {i : ℕ} (hi : i < n) :
    Bit w S k (fun s => (x s).testBit i) :=
  Makes.bit h ⟨⟨i,hi⟩,rfl⟩
theorem of_bit (h : ∀ i < n, Bit w S k (fun s => (x s).testBit i)) :
    Low w S (n*k) n x := by
  simpa [Low, lowBits] using Makes.range (fun i : Fin n => h i i.isLt)
theorem cons {a : σ → Bool} (ha : Bit w S l a) (h : Low w S k n x) :
    Low w S (l+k) (n+1) (fun s => Int.bit (a s) (x s)) := by
  apply Makes.sub (Makes.union ha h)
  rintro _ ⟨⟨(_ | i),hi⟩,rfl⟩
  · left; exact Set.mem_singleton_iff.mpr (funext (fun s => Int.testBit_bit_zero ..))
  · right; exact ⟨⟨i,Nat.lt_of_succ_lt_succ hi⟩, funext (fun s => (Int.testBit_bit_succ ..).symm)⟩
theorem bodd (h : Low w S k (n+1) x) :
    Bit w S k (fun s => (x s).bodd) :=
  (h.bit (Nat.zero_lt_succ _)).congr (fun s => by
    simpa only [Int.bit_decomp] using Int.testBit_bit_zero (x s).bodd (x s).div2)
theorem div2 (h : Low w S k (n+1) x) :
    Low w S k n (fun s => (x s).div2) := by
  apply Makes.sub h
  rintro _ ⟨i,rfl⟩
  exact ⟨i.succ, funext (fun s => by
    simpa only [Fin.val_succ, Int.bit_decomp] using Int.testBit_bit_succ i (x s).bodd (x s).div2)⟩
theorem mask {a : σ → Bool} (h : Low w S k n x) (ha : Bit w S l a) :
    Low w S (k+l+n) n (fun s => if a s then x s else 0) := by
  let T := lowBits n x ∪ {a}
  have h' : Low w T 0 n x := input Set.subset_union_left
  have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
  apply after _ (Makes.union h ha)
  simpa only [Nat.mul_one, Nat.zero_add] using
    of_bit (x:=fun s => if a s then x s else 0) (fun i hi =>
      (Bit.ite ha'.test (h'.bit hi) (.const (k:=0) (Int.testBit 0 i))).congr
        (by intro s; cases a s <;> rfl))
private def carry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def parity (a b c : Bool) : Bool := xor (xor a b) c
private theorem ripple (u v : ℤ) (c : Bool) :
    Int.bit (parity u.bodd v.bodd c)
      (u.div2 + v.div2 + (carry u.bodd v.bodd c).toNat)
    = u + v + c.toNat := by
  have h := Int.bodd_add_div2 u
  have g := Int.bodd_add_div2 v
  cases hu : u.bodd <;> cases hv : v.bodd <;> cases c <;>
    simp [hu, hv, Int.bit_val, parity, carry] at * <;> omega
theorem add_carry (h : Low w S k n x) (g : Low w S l n y)
    {a : σ → Bool} (ha : Bit w S m a) :
    Low w S (k+l+m+2*n) n (fun s => x s + y s + (a s).toNat) := by
  induction n generalizing S k l m x y a with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y ∪ {a}
    have h' : Low w T 0 (n+1) x :=
      input (Set.subset_union_left.trans Set.subset_union_left)
    have g' : Low w T 0 (n+1) y :=
      input (Set.subset_union_right.trans Set.subset_union_left)
    have ha' : Bit w T 0 a := .input (.inr (Set.mem_singleton _))
    apply after _ ((Makes.union h g).union ha)
    exact ((cons (h'.bodd.map₃ g'.bodd ha' parity)
      (ih h'.div2 g'.div2 (h'.bodd.map₃ g'.bodd ha' carry))).congr
        (fun _ => ripple ..)).mono (by omega)
theorem add (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+2*n) n (fun s => x s + y s) := by
  simpa using h.add_carry g (.const (k:=0) false)
theorem lnot (h : Low w S k n x) :
    Low w S (k+n) n (fun s => (x s).lnot) := by
  have h' : Low w (lowBits n x) 0 n x := input Set.Subset.rfl
  apply after _ h
  exact (of_bit (fun _ hi => (h'.bit hi).not.congr
    (fun _ => (Int.testBit_lnot ..).symm))).mono (by omega)
theorem sub (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n) n (fun s => x s - y s) :=
  ((h.add_carry g.lnot (.const (k:=0) true)).congr
    (by intro s; cases y s <;> simp [Int.lnot] <;> omega)).mono (by omega)
private theorem partial_mul (u v : ℤ) :
    Int.bit false (u * v.div2) + (if v.bodd then u else 0) = u * v := by
  conv => rhs; rw [← Int.bodd_add_div2 v, mul_add, mul_left_comm u 2]
  cases v.bodd <;> simp [Int.bit_val, add_comm]
theorem mul (h : Low w S k n x) (g : Low w S l n y) :
    Low w S (k+l+3*n*n) n (fun s => x s * y s) := by
  induction n generalizing S k l y with
  | zero => exact empty
  | succ n ih =>
    let T := lowBits (n+1) x ∪ lowBits (n+1) y
    have h' : Low w T 0 (n+1) x := input Set.subset_union_left
    have g' : Low w T 0 (n+1) y := input Set.subset_union_right
    apply after _ (Makes.union h g)
    exact (((cons (.const (k:=0) false) (ih (h'.cut (by omega)) g'.div2)).add
      (h'.mask g'.bodd)).congr (fun _ => partial_mul ..)).mono (by
        rw [Nat.mul_succ _ n, Nat.mul_succ, Nat.mul_succ, Nat.add_mul]
        omega)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 2*n)) n (fun s => ∑ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Low w S k n (z i)) :
    Low w S (t.card * (k + 3*n*n)) n (fun s => ∏ i ∈ t, z i s) := by
  induction t using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    rw [Nat.succ_mul]
    exact ((h i (by simp)).mul (ih (fun j hj => h j (by simp [hj])))).mono (by omega)
end Low
namespace Digits
variable {x y : σ → ℤ}
theorem low (h : Digits w S k x) (n : ℕ) : Low w S (n*k) n x :=
  .of_bit (fun i _ => h i)
theorem of_small (h : ∀ i < n+2, Bit w S k (fun s => (x s).testBit i))
    (hx : ∀ s, (x s).natAbs ≤ 2^n) : Digits w S k x := by
  intro i
  by_cases hi : i < n+2
  · exact h i hi
  apply (h (n+1) (by omega)).congr
  intro s
  rw [testBit_hi (hx s) (by omega), testBit_hi (hx s) (by omega)]
theorem of_low (h : Low w S k (n+2) x) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S k x :=
  of_small (fun _ => h.bit) hx
theorem add (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s + y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (2)]
  exact of_low ((h.low _).add (g.low _)) bd
theorem sub (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s - y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3)) (fun s => x s - y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3)]
  exact of_low ((h.low _).sub (g.low _)) bd
theorem mul (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (bd : ∀ s, (x s * y s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  rw [Nat.mul_add, Nat.mul_add _ k l, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low ((h.low _).mul (g.low _)) bd
theorem neg (h : Digits w S k x) (n : ℕ) (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    Digits w S ((n+2)*(k+3)) (fun s => -x s) := by
  simpa using (const (k:=0) 0).sub h n (fun s => by simpa using bd s)
theorem sign_test (h : Digits w S k x) (n : ℕ) (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    Test w S k (fun s => x s < 0) :=
  (h (n+1)).test.congr (fun s => by rw [testBit_hi (hx s) (by omega)]; simp)
theorem lt (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  have bd (s) : (x s - y s).natAbs ≤ 2^(n+1) :=
    (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hx s) (hy s)).trans (by rw [pow_succ]; omega))
  exact ((h.sub g _ bd).sign_test _ bd).congr (fun _ => sub_neg)
theorem le (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  rw [Nat.add_comm k l]
  exact (g.lt h n hy hx).not.congr (fun _ => not_lt)
theorem sum (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (2)]
  exact of_low (.sum t (fun i hi => (h i hi).low _)) bd
theorem prod (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s).natAbs ≤ 2^n) :
    Digits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  rw [Nat.mul_add (n+2) k, Nat.mul_comm (n+2) (3*(n+2))]
  exact of_low (.prod t (fun i hi => (h i hi).low _)) bd
theorem prod_sign (t : Finset I) {z : I → σ → ℤ} (h : ∀ i ∈ t, Digits w S k (z i))
    (bd : ∀ i ∈ t, ∀ s, (z i s).natAbs ≤ 1) :
    Digits w S (t.card * (2*(k+6))) (fun s => ∏ i ∈ t, z i s) := by
  apply prod t h 0
  clear h
  intro s
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Int.natAbs_mul]
    exact Nat.mul_le_mul (bd i (by simp) s)
      (ih (fun j hj => bd j (by simp [hj])))
end Digits
namespace Codec
@[simp] theorem len_signed (n : ℕ) : (signed n).len = n+2 := by
  change Nat.card (Fin _) = _
  simp
theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩
theorem Easy.signed_val {x : σ → Signed n} (h : (signed n).Easy w S k x) :
    Digits w S k (fun s => (x s).val) := easy_signed_iff.mp h
end Codec
theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h
theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq (g.signed n hy)
public def NDigits (w : ℕ) (S : Signals σ) (k : ℕ) (x : σ → ℕ) : Prop :=
  Digits w S k (fun s => x s)
namespace NDigits
variable {x y : σ → ℕ}
theorem cast (h : NDigits w S k x) : Digits w S k (fun s => x s) := h
theorem testBit (h : NDigits w S k x) (i : ℕ) : Bit w S k (fun s => (x s).testBit i) := h i
theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk
theorem widen (h : NDigits w S k x) {w' : ℕ} (hw : w ≤ w') :
    NDigits w' S k x := h.cast.widen hw
theorem more (h : NDigits w S k x) {D : Signals σ} (hs : S ⊆ D) :
    NDigits w D k x := h.cast.more hs
theorem const (a : ℕ) : NDigits w S k (fun _ => a) := Digits.const _
theorem congr (h : NDigits w S k x) (he : ∀ s, x s = y s) : NDigits w S k y :=
  (funext he : x = y) ▸ h
theorem after (h : NDigits w S k x) {T : Signals σ} (g : Makes w T l S) :
    NDigits w T (l+k) x := h.cast.after g
theorem pull (h : NDigits w S k x) (f : τ → σ) :
    NDigits w (S.pull f) k (fun t => x (f t)) := h.cast.pull f
theorem comp {c : Codec α} {z : α → ℕ} {a : σ → α} (h : NDigits w c.src k z)
    (g : c.Easy w S l a) :
    NDigits w S (c.len*l+k) (fun s => z (a s)) := h.cast.comp g
theorem ite {P : σ → Prop} [DecidablePred P] (h : Test w S k P)
    (g : NDigits w S l x) (i : NDigits w S m y) :
    NDigits w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  (Digits.ite h g.cast i.cast).congr (fun s => by by_cases hs : P s <;> simp [hs])
theorem by_cases {P : σ → Prop}
    (h : Test w S k P)
    (yes : NDigits w (S.pull Subtype.val) l (fun s : {s // P s} => x s.val))
    (no : NDigits w (S.pull Subtype.val) m (fun s : {s // ¬ P s} => x s.val)) :
    NDigits w S (k+l+m+1) x :=
  Digits.by_cases h yes no
theorem cover [Finite I] {P : I → σ → Prop}
    (h : ∀ i, Test w S k (P i)) (hall : ∀ s, ∃ i, P i s)
    (g : ∀ i, NDigits w (S.pull Subtype.val) l (fun s : {s // P i s} => x s.val)) :
    NDigits w S (Nat.card I * (k+l+2)) x :=
  Digits.cover h hall g
theorem lookup [Finite I] {c : Codec I} {i : σ → I} {a : I → σ → ℕ}
    (hi : c.Easy w S k i) (h : ∀ j, NDigits w S l (a j)) :
    NDigits w S (Nat.card I * (c.len*(k+2)+l+2)) (fun s => a (i s) s) :=
  Digits.lookup hi (fun j => (h j).cast)
theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s
theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s
theorem sum (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∑ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+2))) (fun s => ∑ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_sum]
  apply Digits.sum t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_sum, Int.natAbs_natCast]
  exact bd s
theorem prod (t : Finset I) {z : I → σ → ℕ} (h : ∀ i ∈ t, NDigits w S k (z i)) (n : ℕ)
    (bd : ∀ s, (∏ i ∈ t, z i s) ≤ 2^n) :
    NDigits w S (t.card * ((n+2)*(k+3*(n+2)))) (fun s => ∏ i ∈ t, z i s) := by
  simp only [NDigits, Nat.cast_prod]
  apply Digits.prod t (fun i hi => (h i hi).cast) n
  intro s
  rw [← Nat.cast_prod, Int.natAbs_natCast]
  exact bd s
theorem lt (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)) (fun s => x s < y s) := by
  simpa using h.cast.lt g.cast n (by simpa) (by simpa)
theorem le (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+3)*(k+l+3)+1) (fun s => x s ≤ y s) := by
  simpa using h.cast.le g.cast n (by simpa) (by simpa)
theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)
end NDigits
theorem Codec.Easy.gate_ndigits {c : Codec α} {x : σ → α}
    (h : c.Easy w S k x) (hw : c.len ≤ max 4 w) (f : α → ℕ) :
    NDigits w S (c.len*k+1) (fun s => f (x s)) :=
  h.gate_digits hw (fun a => f a)
theorem Digits.toNat {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+k+1) (fun s => (x s).toNat) :=
  (Digits.ite (h.sign_test n bd) (.const (k:=0) 0) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem Digits.natAbs {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (bd : ∀ s, (x s).natAbs ≤ 2^n) :
    NDigits w S (k+(n+2)*(k+3)+k+1) (fun s => (x s).natAbs) :=
  (Digits.ite (h.sign_test n bd) (h.neg n bd) h).congr
    (by intro s; dsimp only; split <;> omega)
theorem NDigits.sub {x y : σ → ℕ} (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    NDigits w S (2*((n+2)*(k+l+3))+1) (fun s => x s - y s) := by
  have bd (s) : ((x s : ℤ) - y s).natAbs ≤ 2^n := by
    have := hx s
    have := hy s
    omega
  rw [two_mul]
  exact ((h.cast.sub g.cast n bd).toNat n bd).congr (by intro; omega)
namespace Codec
@[simp] theorem len_fin (m : ℕ) : (fin m).len = Nat.clog 2 m := by
  change Nat.card (Fin _) = _
  simp
@[simp] theorem len_tiny (α : Type) [Finite α] : (tiny α).len = Nat.clog 2 (Nat.card α) :=
  len_fin _
theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)
theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h
end Codec
theorem NDigits.fin {x : σ → ℕ} (h : NDigits w S k x) (m : ℕ) (hx : ∀ s, x s < m) :
    (Codec.fin m).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_fin_iff.mpr h
theorem testBit_ofBits_fin (u : Fin n → Bool) (i : Fin n) :
    (Nat.ofBits u).testBit i = u i := by
  simp [i.isLt]
theorem NDigits.ofBits_iff {a : σ → Fin n → Bool} :
    NDigits w S k (fun s => Nat.ofBits (a s)) ↔
    ∀ i, Bit w S k (a · i) := by
  refine ⟨fun h i => (h.testBit i.val).congr (fun _ => testBit_ofBits_fin ..), fun h i => ?_⟩
  change Bit w S k (fun s => (Nat.ofBits (a s)).testBit i)
  simp only [Nat.testBit_ofBits]
  by_cases hi : i < n
  · simpa [hi] using h ⟨i,hi⟩
  · simpa [hi] using (Bit.const false : Bit w S k _)
namespace Codec
theorem ofBits_fin_val (x : Fin m) :
    Nat.ofBits (n:=Nat.clog 2 m) ((fin m).val x) = x.val :=
  (Nat.ofBits_testBit ..).trans
    (Nat.mod_eq_of_lt (x.isLt.trans_le (Nat.le_pow_clog (by decide) m)))
theorem range_fin (u : Fin (Nat.clog 2 m) → Bool) :
    u ∈ Set.range (fin m).val ↔ Nat.ofBits u < m :=
  ⟨by rintro ⟨x,rfl⟩; rw [ofBits_fin_val]; exact x.isLt,
    fun h => ⟨⟨_,h⟩,funext (testBit_ofBits_fin u)⟩⟩
theorem fast_fin (m : ℕ) : (fin m).Fast w ((Nat.clog 2 m + 3)*3) where
  len_le := by rw [len_fin]; omega
  test := by
    have hu : NDigits w (coords (Fin (Nat.clog 2 m))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    exact (hu.lt (.const (k:=0) m) (Nat.clog 2 m)
      (fun u => (Nat.ofBits_lt_two_pow u).le)
      (fun _ => Nat.le_pow_clog (by decide) m)).congr (fun u => (range_fin u).symm)
theorem fast_tiny (α : Type) [Finite α] :
    (tiny α).Fast w ((Nat.clog 2 (Nat.card α) + 3)*3) :=
  (fast_fin _).equiv _
theorem Easy.fin_lt {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)) (fun s => x s < y s) :=
  h.fin_val.lt g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem Easy.fin_le {x y : σ → Fin m} (h : (fin m).Easy w S k x)
    (g : (fin m).Easy w S l y) :
    Test w S ((Nat.clog 2 m+3)*(k+l+3)+1) (fun s => x s ≤ y s) :=
  h.fin_val.le g.fin_val _
    (fun s => (x s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
    (fun s => (y s).isLt.le.trans (Nat.le_pow_clog (by decide) m))
theorem range_signed (u : Fin (n+2) → Bool) :
    u ∈ Set.range (signed n).val ↔
      Nat.ofBits u ≤ 2^n ∨ Nat.ofBits (fun i => !(u i)) < 2^n := by
  have h : (2:ℕ)^n < 2^(n+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  constructor
  · rintro ⟨⟨(a|a),ha⟩,rfl⟩
    · left
      change Nat.ofBits (fun i : Fin (n+2) => a.testBit i) ≤ _
      rw [Nat.ofBits_testBit, Nat.mod_eq_of_lt ((show a ≤ 2^n from ha).trans_lt h)]
      exact ha
    · right
      have ha' : a < 2^n := ha
      change Nat.ofBits (fun i : Fin (n+2) => !!(a.testBit i)) < _
      simp only [Bool.not_not, Nat.ofBits_testBit, Nat.mod_eq_of_lt (ha'.trans h)]
      exact ha'
  · rintro (hu|hu)
    · exact ⟨⟨Nat.ofBits u,hu⟩,funext (testBit_ofBits_fin u)⟩
    · refine ⟨⟨.negSucc (Nat.ofBits (fun i => !(u i))),hu⟩, funext ?_⟩
      intro (i : Fin (n+2))
      change (!(Nat.ofBits (fun j => !(u j))).testBit i) = u i
      rw [testBit_ofBits_fin, Bool.not_not]
theorem fast_signed (n : ℕ) : (signed n).Fast w (7*n+37) where
  len_le := by rw [len_signed]; omega
  test := by
    have hu : NDigits w (coords (Fin (n+2))) 0 Nat.ofBits :=
      NDigits.ofBits_iff.mpr (fun i => .coord i)
    have hv : NDigits w (coords (Fin (n+2))) 1 (fun u => Nat.ofBits (fun i => !(u i))) :=
      NDigits.ofBits_iff.mpr (fun i => (Bit.coord (k:=0) i).not)
    have h : (2:ℕ)^n ≤ 2^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hy := hu.le (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    have hn := hv.lt (.const (k:=0) (2^n)) (n+2)
      (fun _ => (Nat.ofBits_lt_two_pow _).le) (fun _ => h)
    exact ((hy.or hn).congr (fun u => (range_signed u).symm)).mono (by omega)
variable (c : Codec α)
public def pos : c.idx ≃ Fin c.len := Finite.equivFin _
public def encNat : α ↪ Fin (2^c.len) where
  toFun a := ⟨Nat.ofBits (fun i => c.val a (c.pos.symm i)), Nat.ofBits_lt_two_pow _⟩
  inj' a b e := by
    apply c.inj
    funext i
    have h :
        Nat.ofBits (fun i => c.val a (c.pos.symm i)) =
        Nat.ofBits (fun i => c.val b (c.pos.symm i)) := congrArg Fin.val e
    have h' := congrArg (Nat.testBit · (c.pos i)) h
    simpa only [testBit_ofBits_fin, Equiv.symm_apply_apply] using h'
public def embedFin (hm : 2^c.len ≤ m) : α ↪ Fin m :=
  c.encNat.trans (Fin.castLEEmb hm)
theorem testBit_encNat (a : α) (i : c.idx) :
    (c.encNat a).val.testBit (c.pos i) = c.val a i := by
  change (Nat.ofBits (fun j => c.val a (c.pos.symm j))).testBit _ = _
  rw [testBit_ofBits_fin, Equiv.symm_apply_apply]
theorem range_embedFin (hm : 2^c.len ≤ m) (j : Fin m) :
    j ∈ Set.range (c.embedFin hm) ↔
      j.val < 2^c.len ∧ (fun i => j.val.testBit (c.pos i)) ∈ Set.range c.val := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨(c.encNat a).isLt,a,funext (fun i => (c.testBit_encNat a i).symm)⟩
  · rintro ⟨hj,a,ha⟩
    refine ⟨a, Fin.ext ?_⟩
    change Nat.ofBits (fun i => c.val a (c.pos.symm i)) = j.val
    simp only [ha, Equiv.apply_symm_apply, Nat.ofBits_testBit, Nat.mod_eq_of_lt hj]
public abbrev order : LinearOrder α := LinearOrder.lift' c.encNat c.encNat.injective
variable {c} {x y : σ → α}
theorem easy_encNat_iff :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  constructor
  · intro h i
    exact (h.testBit (c.pos i)).congr (fun _ => c.testBit_encNat ..)
  · intro h
    exact NDigits.ofBits_iff.mpr (fun i => h (c.pos.symm i))
theorem Easy.encNat (h : c.Easy w S k x) :
    (fin (2^c.len)).Easy w S k (fun s => c.encNat (x s)) := easy_encNat_iff.mpr h
theorem easy_embedFin_iff (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) ↔ c.Easy w S k x := by
  rw [easy_fin_iff]
  exact (easy_fin_iff (x:=fun s => c.encNat (x s))).symm.trans easy_encNat_iff
theorem Easy.embedFin (h : c.Easy w S k x) (hm : 2^c.len ≤ m) :
    (fin m).Easy w S k (fun s => c.embedFin hm (x s)) := (easy_embedFin_iff hm).mpr h
theorem Easy.order_lt (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)) (fun s => c.order.lt (x s) (y s)) :=
  h.encNat.fin_val.lt g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Easy.order_le (h : c.Easy w S k x) (g : c.Easy w S l y) :
    Test w S ((c.len+3)*(k+l+3)+1) (fun s => c.order.le (x s) (y s)) :=
  h.encNat.fin_val.le g.encNat.fin_val _
    (fun _ => (c.encNat _).isLt.le) (fun _ => (c.encNat _).isLt.le)
theorem Fast.range_embedFin (h : c.Fast w k) (hm : 2^c.len ≤ m) :
    Test w (fin m).src ((Nat.clog 2 m + 3) * 3 + k + 1)
      (fun j => j ∈ Set.range (c.embedFin hm)) := by
  have he := (Easy.id (w:=w) (k:=0) (fin m)).fin_val
  have hm' := Nat.le_pow_clog (b:=2) (by decide) m
  have hlt := he.lt (.const (k:=0) (2^c.len)) (Nat.clog 2 m)
    (fun j => j.isLt.le.trans hm') (fun _ => hm.trans hm')
  have hr := h.check_input (fun (j : Fin m) i => j.val.testBit (c.pos i))
    (fun i => he.testBit (c.pos i))
  exact (hlt.and hr).congr (fun j => (c.range_embedFin hm j).symm)
end Codec
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.DSLLift
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {σ α β : Type} {w k : ℕ}
namespace Codec
variable {c : Codec α} {d : Codec β} {f : α → β} {p q : ℕ}
theorem Easy.from_input (c : Codec α) (g : σ → α) : c.Easy w (c.ofFn g) k g :=
  fun i => Bit.input ⟨i, rfl⟩
lemma Easy.decoder (h : c.Easy w (d.ofFn f) q _root_.id) :
    ∃ g : β → c.idx → Bool, (word _).Easy w d.src q g ∧ ∀ x, g (f x) = c.val x := by
  rw [← d.pull_src] at h
  choose t ht he using fun i => (h i).extend
  exact ⟨fun y i => t i y, ht, fun x => funext (fun i => he i x)⟩
lemma Easy.injective (h : c.Easy w (d.ofFn f) q _root_.id) : Function.Injective f := by
  obtain ⟨g, -, hg⟩ := h.decoder
  exact fun _ _ e => c.inj (by rw [← hg, ← hg, e])
theorem Fast.test_image_exists (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {R : α → Prop} {r : ℕ} (hr : Test w c.src r R) :
    Test w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (fun y => ∃ x, f x = y ∧ R x) := by
  obtain ⟨g, hg, hgf⟩ := hb.decoder
  let T := d.src ∪ (word _).ofFn g
  have hread : (word _).Easy w T 0 g := (Easy.from_input _ _).more Set.subset_union_right
  have htest := (hc.test_exists hr).rewire (u := g) hread
  choose out ho he using fun i => (hf i).extend_src
  have checks : Test w T (d.len*(p+2)) (fun y => ∀ i, out i (g y) = d.val y i) := by
    apply Test.all
    intro i
    have t : Bit w T p (fun y => out i (g y)) := by simpa using (ho i).comp_word (u := g) hread
    exact t.eq (l := 0) ((Bit.src d i).more Set.subset_union_left)
  apply Test.after _ hg.make.keep
  refine ((htest.and checks).congr ?_).mono (by omega)
  intro y
  constructor
  · rintro ⟨⟨x, hx, h⟩, h'⟩
    exact ⟨x, d.inj (funext fun i => by rw [← he, hx, h']), h⟩
  · rintro ⟨x, rfl, h⟩
    exact ⟨⟨x, (hgf x).symm, h⟩, fun i => by rw [hgf, he]⟩
theorem Fast.test_image (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) :
    Test w d.src (c.len*q + (k + d.len*(p+2)+2)) (fun y => y ∈ Set.range f) :=
  (hc.test_image_exists hf hb (r := 0) (.const True)).congr (by simp [Set.mem_range])
theorem Fast.digits_extend (hc : c.Fast w k) (hf : d.Easy w c.src p f)
    (hb : c.Easy w (d.ofFn f) q id) {z : α → ℤ} {r : ℕ} (hz : Digits w c.src r z) :
    Digits w d.src (c.len*q + (k+r + d.len*(p+2)+2)) (Function.extend f z (fun _ => 0)) := by
  intro i
  apply test_bit_iff.mp
  apply (hc.test_image_exists hf hb (hz i).test).congr
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    simp [hb.injective.eq_iff, hb.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hy]
    simp [show ∀ x, f x ≠ y from not_exists.mp hy]
    exact Nat.zero_testBit _
variable {I : Type}
public def patch (c : Codec α) (e : c.idx ↪ I) (x : α) : I → Bool :=
  Function.extend e (c.val x) (fun _ => false)
theorem patch_apply (e : c.idx ↪ I) (x : α) (i : c.idx) :
    c.patch e x (e i) = c.val x i :=
  e.injective.extend_apply ..
theorem patch_outside (e : c.idx ↪ I) (x : α) {j : I} (hj : j ∉ Set.range e) :
    c.patch e x j = false :=
  Function.extend_apply' _ _ _ hj
theorem patch_injective (e : c.idx ↪ I) : Function.Injective (c.patch e) :=
  fun _ _ h => c.inj (funext fun i => by rw [← patch_apply e, h, patch_apply])
public def intoFin (c : Codec α) {n : ℕ} (h : c.len ≤ n) : c.idx ↪ Fin n :=
  (Finite.equivFin c.idx).toEmbedding.trans (Fin.castLEEmb h)
variable [Finite I]
variable {S : Signals σ} {x : σ → α}
theorem Easy.patch (h : c.Easy w S k x) (e : c.idx ↪ I) :
    (word _).Easy w S k (fun s => c.patch e (x s)) := by
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    exact (h i).congr (fun s => (patch_apply ..).symm)
  · exact (Bit.const false).congr (fun s => (patch_outside e _ hj).symm)
theorem Easy.of_patch {e : c.idx ↪ I}
    (h : (word _).Easy w S k (fun s => c.patch e (x s))) : c.Easy w S k x :=
  fun i => (h (e i)).congr (fun _ => patch_apply ..)
end Codec
public def JointPairs {I A : Type} (R : σ → Prop) (table : σ → I → A) (x : I → A) : Prop :=
  ∀ i j, ∃ t, R t ∧ table t i = x i ∧ table t j = x j
lemma JointPairs.of_mem {I A : Type} {R : σ → Prop} {table : σ → I → A} {t : σ} (h : R t) :
    JointPairs R table (table t) :=
  fun _ _ => ⟨t, h, rfl, rfl⟩
namespace JointPairs
variable {S D : Signals σ} {q : ℕ}
public abbrev Script (k q : ℕ) := Fin k → Fin q → Bool
private theorem helpers (hq : max 4 w ≤ q) (h : Makes w S k D)
    (I : Type) :
    ∃ H : σ → Script k q,
      ∀ (E : I → Set σ), (∀ i j, (E i ∩ E j).Nonempty) →
      ∀ x, (∀ b ∈ available S, ∃ i, ∀ t ∈ E i, b t = b x) →
      ∀ y : Script k q, (∀ l, ∃ i, ∀ t ∈ E i, H t l = y l) →
        H x = y ∧ ∀ b ∈ D, ∃ i, ∀ t ∈ E i, b t = b x := by
  induction h with
  | stop h =>
    refine ⟨fun _ _ _ => false, fun E hE x hx y hy => ⟨funext fun l => ?_, fun _ hb => hx _ (h hb)⟩⟩
    obtain ⟨i, hi⟩ := hy l
    obtain ⟨t, ht, _⟩ := hE i i
    exact hi t ht
  | @step S k D n hn A hA f _ ih =>
    obtain ⟨H, hH⟩ := ih
    let enc := (Codec.word _).patch (Fin.castLEEmb (hn.trans hq))
    have hi : Function.Injective enc := Codec.patch_injective _
    let recd (x) := enc (A · x)
    refine ⟨fun x => Fin.cons (recd x) (H x), fun E hE x hx y hy => ?_⟩
    obtain ⟨j, hj⟩ := hy 0
    simp only [Fin.cons_zero] at hj
    have ha (t) (ht : t ∈ E j) : (A · t) = (A · x) := by
      funext a
      obtain ⟨i, hb⟩ := hx _ (hA a)
      obtain ⟨u, hu, hui⟩ := hE j i
      exact (congrFun (hi ((hj t ht).trans (hj u hu).symm)) a).trans (hb u hui)
    have h0 : recd x = y 0 := by
      obtain ⟨t, ht, _⟩ := hE j j
      exact (congrArg enc (ha t ht)).symm.trans (hj t ht)
    rw [available_insert] at hH
    obtain ⟨he, h⟩ := hH E hE x
      (by
        rintro _ (rfl|hb)
        · exact ⟨j, fun t ht => congrArg f (ha t ht)⟩
        · exact hx _ hb)
      (fun l => y l.succ) (fun l => by simpa using hy l.succ)
    refine ⟨?_, h⟩
    simp only [h0, he]
    exact Fin.cons_self_tail y
public def view (c : Codec σ) (x : σ) (y : Script k q) : c.idx ⊕ Fin k → Fin q → Bool :=
  Sum.elim (fun i _ => c.val x i) y
theorem lift {c : Codec σ} {R : σ → Prop} (h : Test w c.src k R)
    (hq : max 4 w ≤ q) (hne : Nonempty (c.idx ⊕ Fin k)) :
    ∃ H : σ → Script k q, ∀ x y,
      (JointPairs R (fun t => view c t (H t)) (view c x y) ↔ R x ∧ H x = y) := by
  classical
  have hd := h.bit
  obtain ⟨H, hH⟩ := helpers hq hd (c.idx ⊕ Fin k)
  refine ⟨H, fun x y => ⟨fun hp => ?_, ?_⟩⟩
  · let E (i) := {t | R t ∧ view c t (H t) i = view c x y i}
    have hE (i j) : (E i ∩ E j).Nonempty :=
      let ⟨t, ht, hi, hj⟩ := hp i j
      ⟨t, ⟨ht, hi⟩, ht, hj⟩
    obtain ⟨he, hs⟩ := hH E hE x (by
      rintro _ (⟨i, rfl⟩|⟨b, rfl⟩)
      · exact ⟨.inl i, fun _ ht => congrFun ht.2 ⟨0, by omega⟩⟩
      · exact hne.elim fun i => ⟨i, fun _ _ => rfl⟩)
      y (fun l => ⟨.inr l, fun _ ht => ht.2⟩)
    obtain ⟨i, hi⟩ := hs _ rfl
    obtain ⟨t, ht, _⟩ := hE i i
    exact ⟨(decide_eq_decide.mp (hi t ht)).mp ht.1, he⟩
  · rintro ⟨hx, rfl⟩
    exact JointPairs.of_mem hx
section
open Codec
public abbrev scriptCodec (k q : ℕ) : Codec (Script k q) := pi fun _ => word _
public def count (c : Codec σ) (k : ℕ) := Nat.card ((c.idx ⊕ Fin k) × (c.idx ⊕ Fin k))
theorem count_eq (c : Codec σ) (k : ℕ) : count c k = (c.len + k) ^ 2 := by
  simp [count, Nat.card_prod, Nat.card_sum, len, pow_two]
public def width (c : Codec σ) (k q : ℕ) := Nat.clog 2 (count c k) + (q + q)
private def pair (c : Codec σ) (k : ℕ) :
    Fin (count c k) ≃ (c.idx ⊕ Fin k) × (c.idx ⊕ Fin k) :=
  (Finite.equivFin _).symm
private abbrev queryCodec (c : Codec σ) (k q : ℕ) :=
  (fin (count c k)).prod ((word (Fin q)).prod (word (Fin q)))
private theorem len_query (c : Codec σ) (k q : ℕ) : (queryCodec c k q).len = width c k q := by
  have e (m) : (fin m).len = Nat.clog 2 m := Nat.card_fin _
  simp [queryCodec, e, width]
variable {c : Codec σ} {n : ℕ}
public def request (hn : width c k q ≤ n) (x : σ) (y : Script k q)
    (i : Fin (count c k)) : Fin n → Bool :=
  (queryCodec c k q).patch ((queryCodec c k q).intoFin ((len_query ..).le.trans hn))
    (i, view c x y (pair c k i).1, view c x y (pair c k i).2)
theorem easy_request (hn : width c k q ≤ n) {S : Signals α} {r : ℕ}
    {x : α → σ} {y : α → Script k q}
    (hx : c.Easy w S r x) (hy : (scriptCodec k q).Easy w S r y)
    (i : Fin (count c k)) :
    (word _).Easy w S r (fun a => request hn (x a) (y a) i) := by
  have h (j : _) : (word _).Easy w S r (fun a => view c (x a) (y a) j) := by
    cases j with
    | inl j => exact fun _ => hx j
    | inr j => exact hy.apply j
  unfold request
  exact Easy.patch (Easy.prod (.const _) ((h _).prod (h _))) _
theorem realize (hn : width c k q ≤ n) (hq : max 4 w ≤ q) (hk : 0 < k)
    {R : σ → Prop} (h : Test w c.src k R) :
    ∃ (allow : (Fin n → Bool) → Bool) (H : σ → Script k q),
      ∀ x y, ((∀ i, allow (request hn x y i) = true) ↔ R x ∧ H x = y) := by
  classical
  obtain ⟨H, hH⟩ := lift h hq ⟨.inr ⟨0, hk⟩⟩
  let allow (r) := decide (∃ (x : σ) (i : Fin (count c k)), R x ∧ request hn x (H x) i = r)
  refine ⟨allow, H, fun x y => ⟨fun ha => (hH x y).mp ?_, ?_⟩⟩
  · intro j l
    obtain ⟨i, hi⟩ := (pair c k).surjective (j, l)
    obtain ⟨t, i', ht, he⟩ := of_decide_eq_true (ha i)
    unfold request at he
    have hp := patch_injective _ he
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    exact ⟨t, ht, by rwa [hi] at hp⟩
  · rintro ⟨hx, rfl⟩ i
    exact decide_eq_true ⟨x, i, hx, rfl⟩
end
end JointPairs
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.DiskBasic
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
section Area
variable (x y z : Plane)
@[simp] theorem wedge_zero : wedge x 0 = 0 := by simp [wedge]
@[simp] theorem zero_wedge : wedge 0 x = 0 := by simp [wedge]
@[simp] theorem wedge_self : wedge x x = 0 := by simp [wedge, mul_comm]
@[simp] theorem wedge_neg : wedge x (-y) = -wedge x y := by simp [wedge]; ring
@[simp] theorem neg_wedge : wedge (-x) y = -wedge x y := by simp [wedge]; ring
theorem wedge_flip : wedge y x = -wedge x y := by unfold wedge; ring
theorem wedge_add : wedge x (y + z) = wedge x y + wedge x z := by simp [wedge]; ring
theorem add_wedge : wedge (x + y) z = wedge x z + wedge y z := by simp [wedge]; ring
variable (a b : List Plane)
@[simp] theorem area_nil : area [] = 0 := rfl
theorem area_cons : area (x::a) = area a + wedge x a.sum := rfl
@[simp] theorem area_singleton : area [x] = 0 := by simp [area_cons]
@[simp] theorem area_cons_zero : area (0::a) = area a := by simp [area_cons]
theorem area_append :
    area (a ++ b) = area a + area b + wedge a.sum b.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.cons_append, area_cons, ih, List.sum_append, wedge_add,
      List.sum_cons, add_wedge]
    ring
theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]
theorem area_cycle (h : a.sum + b.sum = 0) : area (a ++ b) = area (b ++ a) := by
  rw [area_append_closed _ _ h, area_append_closed, add_comm]
  rwa [add_comm]
theorem area_cons_closed (h : x + a.sum = 0) : area (x::a) = area a := by
  simp [area_cons, eq_neg_of_add_eq_zero_left h]
@[simp] theorem area_reverse : area a.reverse = -area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.reverse_cons, area_append, ih, area_singleton, area_cons,
      List.sum_reverse, List.sum_singleton, wedge_flip]
    ring
theorem sum_map_neg : (a.map (-·)).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons _ _ ih => simp [ih, add_comm]
@[simp] theorem area_map_neg : area (a.map (-·)) = area a := by
  induction a with
  | nil => simp
  | cons _ _ ih =>
    rw [List.map_cons, area_cons, ih, area_cons, sum_map_neg]
    simp
@[simp] theorem area_append_zero : area (a ++ 0::b) = area (a ++ b) := by
  simp [area_append]
@[simp] theorem area_concat_zero : area (a ++ [0]) = area a := by simp [area_append]
@[simp] theorem area_replicate_zero (n : ℕ) : area (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ] using ih
end Area
section Flow
variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}
theorem Flow.mono (h : G.Flow b u) {b' : List (Dart V)} (hsub : b ⊆ b') :
    G.Flow b' u := ⟨h.sum, fun d hd => h.neg d (mt (@hsub d) hd)⟩
variable [IsAddTorsionFree A]
theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)
theorem sum_internal_zero [DecidableEq V] [Fintype V]
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    ∑ d ∈ b.toFinsetᶜ, u d = 0 := by
  refine Finset.sum_involution (fun d _ => G.flip d) ?_ ?_ ?_ (fun _ _ => G.flip_flip _)
  · intro d hd
    rw [hn d (by simpa using hd), add_neg_cancel]
  · intro d hd ne eq
    exact ne (neg_eq_self.mp (by simpa [eq] using (hn d (by simpa using hd)).symm))
  · simp only [Finset.mem_compl, List.mem_toFinset]
    intro d hd hm
    exact hd (by rwa [← G.flip_flip d, hs _ hm])
theorem sum_boundary_eq [Fintype V] (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d)
    (hn : ∀ d ∉ b, u (G.flip d) = - u d) :
    (b.map u).sum = ∑ v : V, ∑ p, u (v,p) := by
  classical
  rw [← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl b.toFinset,
    sum_internal_zero hs hn, add_zero, List.sum_toFinset _ hb]
theorem Flow.boundary_sum [Finite V] (h : G.Flow b u) (hb : b.Nodup)
    (hs : ∀ d ∈ b, G.flip d = d) :
    (b.map u).sum = 0 := by
  let := Fintype.ofFinite V
  simp [sum_boundary_eq hb hs h.neg, h.sum]
theorem Disk.closed (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) : G.Disk [] := by
  intro u hu
  have hb : b.map u = List.replicate b.length 0 := by
    rw [List.eq_replicate_iff]
    refine ⟨List.length_map .., ?_⟩
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    exact hu.zero _ (by simp) (hs d hd)
  rw [h u (hu.mono (by simp)), hb, area_replicate_zero]
  rfl
theorem Disk.limited (h : G.Disk b) (hs : ∀ d ∈ b, G.flip d = d) (k : ℕ) :
    G.Limited k :=
  ⟨0, fun u hu _ => h.closed hs u hu⟩
theorem Panel.limited {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : G.Limited 0 := by
  apply h.disk.limited
  simp
end Flow
section Rename
variable {V W : Type} {G : Map V} {b : List (Dart V)} (e : V ≃ W)
theorem totalArea_eq [Fintype V] (u : Dart V → Plane) :
    totalArea u = ∑ v, vertexArea u v :=
  finsum_eq_sum_of_fintype _
theorem totalArea_comp (u : Dart W → Plane) :
    totalArea (u ∘ onDart e) = totalArea u :=
  finsum_comp_equiv e (f := vertexArea u)
theorem flow_rename_iff {A : Type} [AddCommGroup A] (u : Dart W → A) :
    (G.rename e).Flow (b.map (onDart e)) u ↔ G.Flow b (u ∘ onDart e) := by
  have hinj : Function.Injective (onDart e) :=
    fun _ _ h => by simpa [onDart] using congrArg (onDart e.symm) h
  constructor
  · intro h
    refine ⟨fun v => h.sum (e v), ?_⟩
    rintro ⟨v,p⟩ hd
    simp only [Function.comp_apply]
    rw [← rename_flip_apply]
    exact h.neg _ (mt (List.mem_map_of_injective hinj).mp hd)
  · intro h
    constructor
    · intro w
      obtain ⟨v,rfl⟩ := e.surjective w
      exact h.sum v
    · rintro ⟨w,p⟩ hd
      obtain ⟨v,rfl⟩ := e.surjective w
      rw [G.rename_flip_apply e (v,p)]
      exact h.neg (v,p) (fun hm => hd (List.mem_map_of_mem hm))
theorem Disk.rename (h : G.Disk b) : (G.rename e).Disk (b.map (onDart e)) := by
  intro u hu
  rw [← totalArea_comp e, List.map_map]
  exact h _ ((flow_rename_iff e u).mp hu)
theorem OpenLift.rename (h : G.OpenLift b) : (G.rename e).OpenLift (b.map (onDart e)) := by
  intro l hl hs
  obtain ⟨u, hu, he, ha⟩ := h l (by simpa using hl) hs
  have hc : (u ∘ onDart e.symm) ∘ onDart e = u := by funext d; simp [onDart]
  refine ⟨u ∘ onDart e.symm, ?_, ?_, ?_⟩
  · rwa [flow_rename_iff, hc]
  · rwa [List.map_map, hc]
  · rwa [totalArea_comp]
theorem Panel.rename {n : ℕ} {terminal : V → Option (Fin n)}
    (h : G.Panel terminal) : (G.rename e).Panel (terminal ∘ e.symm) := by
  refine ⟨h.preconn.rename e, fun i => ⟨e (h.root i), ?_, ?_⟩, ?_, ?_⟩
  · simpa using h.terminal_root i
  · intro w hw
    rw [← h.eq_root hw, e.apply_symm_apply]
  · intro w hw
    rw [rename_flip]
    simp [onDart, h.stub (e.symm w) hw]
  · intro r hr
    have := (h.disk_of (e.symm ∘ r) hr).rename e
    simpa [List.map_ofFn, Function.comp_def, onDart] using this
end Rename
section Join
variable {I : Type} {V B : I → Type}
    (G : (i : I) → Map (V i))
    (stub : (i : I) → B i → Dart (V i))
    (hinj : ∀ i, Function.Injective (stub i))
    (hfix : ∀ i s, (G i).flip (stub i s) = stub i s)
    (φ : Sigma B → Sigma B)
    (hinv : Function.Involutive φ)
public abbrev embedDart (i : I) : Dart (V i) → Dart (Sigma V) :=
  onDart (Sigma.mk i)
public def embedStub (s : Sigma B) : Dart (Sigma V) :=
  embedDart s.1 (stub s.1 s.2)
public def joinFlip (d : Dart (Sigma V)) : Dart (Sigma V) := by
  classical
  exact if h : (d.1.2,d.2) ∈ Set.range (stub d.1.1) then
    embedStub stub (φ ⟨d.1.1,h.choose⟩)
  else
    embedDart d.1.1 ((G d.1.1).flip (d.1.2,d.2))
include hinj in
private theorem joinFlip_stub (s : Sigma B) :
    joinFlip G stub φ (embedStub stub s) = embedStub stub (φ s) := by
  classical
  have h := Set.mem_range_self (f := stub s.1) s.2
  unfold joinFlip
  split
  · change embedStub stub (φ ⟨s.1,h.choose⟩) = _
    rw [hinj _ h.choose_spec]
  · exact False.elim (by rename_i he; exact he h)
private theorem joinFlip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    joinFlip G stub φ (embedDart i d) = embedDart i ((G i).flip d) :=
  dif_neg hd
theorem dart_cases {P : Dart (Sigma V) → Prop}
    (h : ∀ i d, P (embedDart i d)) : ∀ d, P d :=
  fun d => h d.1.1 (d.1.2,d.2)
theorem stub_cases {P : Dart (Sigma V) → Prop}
    (hs : ∀ s, P (embedStub stub s))
    (ho : ∀ i d, d ∉ Set.range (stub i) → P (embedDart i d)) : ∀ d, P d :=
  dart_cases fun i d => by
    by_cases hd : d ∈ Set.range (stub i)
    · obtain ⟨s,rfl⟩ := hd
      exact hs ⟨i,s⟩
    · exact ho i d hd
public def join : Map (Sigma V) where
  flip := joinFlip G stub φ
  involutive := by
    refine stub_cases stub ?_ ?_
    · intro s
      rw [joinFlip_stub G stub hinj, joinFlip_stub G stub hinj, hinv]
    · intro i d hd
      have he : (G i).flip d ∉ Set.range (stub i) := by
        rintro ⟨s,e⟩
        exact hd ⟨s, (G i).involutive.injective ((hfix i s).trans e)⟩
      rw [joinFlip_other _ _ _ _ _ hd, joinFlip_other _ _ _ _ _ he, flip_flip]
theorem join_flip_stub (s : Sigma B) :
    ((join G stub hinj hfix φ hinv)).flip (embedStub stub s) = embedStub stub (φ s) :=
  joinFlip_stub G stub hinj φ s
theorem join_flip_other (i : I) (d : Dart (V i)) (hd : d ∉ Set.range (stub i)) :
    ((join G stub hinj hfix φ hinv)).flip (embedDart i d) = embedDart i ((G i).flip d) :=
  joinFlip_other G stub φ i d hd
theorem join_inner (i : I) {x y : V i} (h : (G i).Reach x y) : ((join G stub hinj hfix φ hinv)).Reach ⟨i,x⟩ ⟨i,y⟩ := by
  refine h.map _ ?_
  intro d
  by_cases hd : d ∈ Set.range (stub i)
  · obtain ⟨s,rfl⟩ := hd
    rw [hfix i s]; exact Relation.ReflTransGen.refl
  · have := ((join G stub hinj hfix φ hinv)).reach_flip (embedDart i d)
    rw [join_flip_other _ _ _ _ _ _ _ _ hd] at this
    exact this
public def WiringReach : I → I → Prop :=
  Relation.ReflTransGen fun i j => ∃ s, (φ ⟨i,s⟩).1 = j
theorem join_reach_iff (conn : ∀ i, (G i).Preconn) (x y : Sigma V) :
    ((join G stub hinj hfix φ hinv)).Reach x y ↔ WiringReach φ x.1 y.1 := by
  constructor
  · have step : ∀ d, WiringReach φ d.1.1 (((join G stub hinj hfix φ hinv)).flip d).1.1 := by
      refine stub_cases stub ?_ ?_
      · intro s
        rw [join_flip_stub]
        exact .tail .refl ⟨s.2,rfl⟩
      · intro i d hd
        rw [join_flip_other _ _ _ _ _ _ _ _ hd]
        exact .refl
    intro h
    exact h.induct (P := fun y => WiringReach φ x.1 y.1) .refl
      fun v p ih => Relation.ReflTransGen.trans ih (step (v,p))
  · obtain ⟨j,y⟩ := y
    change WiringReach φ x.1 j → _
    intro h
    induction h with
    | refl =>
      exact join_inner _ _ _ _ _ _ x.1 (conn x.1 x.2 y)
    | @tail i j _ e ih =>
      obtain ⟨s,rfl⟩ := e
      have k := ((join G stub hinj hfix φ hinv)).reach_flip (embedStub stub ⟨i,s⟩)
      rw [join_flip_stub] at k
      exact ((ih _).trans k).trans (join_inner _ _ _ _ _ _ _ (conn _ _ _))
theorem join_preconn_iff [∀ i, Nonempty (V i)] (conn : ∀ i, (G i).Preconn) :
    ((join G stub hinj hfix φ hinv)).Preconn ↔ ∀ i j, WiringReach φ i j :=
  ⟨fun h i j =>
    (join_reach_iff _ _ _ _ _ _ conn _ _).mp
      (h ⟨i,Classical.ofNonempty⟩ ⟨j,Classical.ofNonempty⟩),
   fun h x y => (join_reach_iff _ _ _ _ _ _ conn x y).mpr (h _ _)⟩
theorem totalArea_sigma [Fintype I] [∀ i, Finite (V i)]
    (u : Dart (Sigma V) → Plane) :
    totalArea u = ∑ i, totalArea (u ∘ embedDart i) := by
  let : ∀ i, Fintype (V i) := fun _ => Fintype.ofFinite _
  simp only [totalArea_eq]
  exact Fintype.sum_sigma _
end Join
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

-- Tensor.Diagonal.GrammarKnit
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Knit (b : ℕ) (D : Type) where
  R : Type
  [finite : Finite R]
  terminal : R → Option (Fin b)
  bit : R → Bool
  K : Type
  sock : R → Port → Socket K
  pos : 0 < b
  sound {V : Type} [Finite V] (hne : Nonempty V) (G : Map V) (f : V → R)
      (hm : G.Match (onPorts sock f))
      (hr : ((Multiset.tab f).map terminal).count (some ⟨0,pos⟩) ≤ 1) :
      Function.Injective (onPorts sock f) ∧ G.Panel (terminal ∘ f)
  charge : R → D → ℤ
  heat : R → ℕ
public noncomputable instance _inst_05e0_finite_1 : ∀ {b : ℕ} {D : Type} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit b D), Finite.{1} self.R := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.finite
namespace Knit
variable {b : ℕ} {D : Type} (L : Knit b D)
public def roots (m : Multiset L.R) : ℕ :=
  (m.map L.terminal).count (some ⟨0, L.pos⟩)
public def Exposes (x : Fin b → Bool) (m : Multiset L.R) : Prop :=
  ∀ r ∈ m, ∀ i, L.terminal r = some i → L.bit r = x i
public structure Valid (x : Fin b → Bool) (m : Multiset L.R) : Prop where
  bal : Bal L.sock m
  roots : L.roots m = 1
  exposes : L.Exposes x m
public structure Cfg (x : Fin b → Bool) where
  rows : Multiset L.R
  valid : L.Valid x rows
theorem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.Cfg.ext {b : ℕ} {D : Type} (L : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit b D) {x : Fin b → Bool} {a c : L.Cfg x} : Eq.{1} a.rows c.rows → Eq.{1} a c := by cases a; cases c; intros; simp_all
public def cost (m : Multiset L.R) : D → ℤ :=
  (m.map L.charge).sum
variable {L} {x : Fin b → Bool} {m : Multiset L.R} {V : Type} [Finite V]
@[simp] theorem exposes_tab {f : V → L.R} :
    L.Exposes x (Multiset.tab f) ↔ ∀ v i, L.terminal (f v) = some i → L.bit (f v) = x i := by
  simp [Exposes]
theorem Valid.nonempty (h : L.Valid x m) {f : V → L.R}
    (hf : Multiset.tab f = m) : Nonempty V := by
  have hcount := h.roots
  rw [Knit.roots, ← hf, Multiset.map_tab, Multiset.count_tab] at hcount
  obtain ⟨⟨v, _⟩⟩ := (Nat.card_pos_iff.mp (Nat.one_pos.trans_eq hcount.symm)).1
  exact ⟨v⟩
theorem Valid.sound (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m)
    {G : Map V} (hm : G.Match (onPorts L.sock f)) :
    Function.Injective (onPorts L.sock f) ∧ G.Panel (L.terminal ∘ f) := by
  subst m
  exact L.sound (h.nonempty rfl) G f hm h.roots.le
theorem Valid.exists_match (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    ∃ G : Map V, G.Match (onPorts L.sock f) := by
  subst m
  exact bal_tab.mp h.bal
theorem Valid.sock_inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective (onPorts L.sock f) := by
  obtain ⟨_,hm⟩ := h.exists_match hf
  exact (h.sound hf hm).1
theorem Valid.inj (h : L.Valid x m) {f : V → L.R} (hf : Multiset.tab f = m) :
    Function.Injective f := by
  intro v w h'
  have : ((v,0) : Dart V) = (w,0) := h.sock_inj hf (by simp [onPorts, h'])
  exact congrArg Prod.fst this
theorem Valid.nodup (h : L.Valid x m) : m.Nodup := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  exact Multiset.nodup_tab.mpr (h.inj rfl)
public instance : Fintype (L.Cfg x) := by
  letI := Fintype.ofFinite L.R
  have : Finite (L.Cfg x) :=
    Finite.of_injective (fun c => (⟨c.rows, c.valid.nodup⟩ : Finset L.R))
      fun _ _ h => Cfg.ext _ (congrArg Finset.val h)
  exact Fintype.ofFinite _
theorem roots_eq_of_panel {f : V → L.R} {G : Map V} (hp : G.Panel (L.terminal ∘ f)) :
    L.roots (Multiset.tab f) = 1 := by
  rw [roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v, hv, huniq⟩ := hp.each ⟨0,L.pos⟩
  exact ⟨⟨fun a b => Subtype.ext ((huniq a a.2).trans (huniq b b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩
theorem existsUnique_valid (hb : Bal L.sock m) (hroot : L.roots m ≤ 1) (hne : m ≠ 0) :
    ∃! x, L.Valid x m := by
  obtain ⟨V,_,f,rfl⟩ := Multiset.exists_tab m
  obtain ⟨G,hm⟩ := bal_tab.mp hb
  have hV : Nonempty V := by
    exact Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (by simpa [← Multiset.card_eq_zero] using hne))
  obtain ⟨_,hp⟩ := L.sound hV G f hm hroot
  refine ⟨(fun i => L.bit (f (hp.root i))), ⟨hb, roots_eq_of_panel hp, ?_⟩, ?_⟩
  · rw [exposes_tab]
    intro v i hv
    rw [hp.eq_root hv]
  · intro x hx
    funext i
    exact (exposes_tab.mp hx.exposes _ i (hp.terminal_root i)).symm
end Knit
public structure Kit (b : ℕ) (D : Type) extends Knit b D where
  wt : R → ℤ
  cheap : ∀ r, |wt r| ≤ 1
public def Kit.weight {b : ℕ} {D : Type} (L : Kit b D) (m : Multiset L.R) : ℤ :=
  (m.map L.wt).prod
public structure CostGate (D : Type) where
  slope : D → ℤ
  limit : D → ℤ
  τ : D
namespace CostGate
variable {D : Type}
public def Accept (C : CostGate D) (j : ℤ) (cost : D → ℤ) : Prop :=
  ∀ d, cost d + C.slope d * j ≤ C.limit d
public def exponent (C : CostGate D) (j : ℤ) (cost : D → ℤ) : ℤ :=
  j + cost C.τ
end CostGate
variable {D I : Type} [Fintype I] {b : I → ℕ}
  (bundle : ∀ i, Kit (b i) D) (C : CostGate D)
open Classical in
public def bundleValue (x : ∀ i, Fin (b i) → Bool) (j : ℤ) : ℝ :=
  ∑ c : ∀ i, (bundle i).Cfg (x i),
    let cost := ∑ i, (bundle i).cost (c i).rows
    if C.Accept j cost then
      cash (C.exponent j cost) * ((∏ i, (bundle i).weight (c i).rows : ℤ) : ℝ)
    else 0
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.PatchSpec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch
public structure Piece (s : ℕ) where
  n : ℕ
  size : n ≤ 3*s
  G : Map (Fin n)
  rule : Fin n → LocalRule
  leg : Fin s → Dart (Fin n)
  inj : Function.Injective leg
  fixed (i : Fin s) : G.flip (leg i) = leg i
  preconn : G.Preconn
  disk : G.Disk (List.ofFn leg)
  e : ℤ
namespace Piece
variable {s : ℕ}
public def eval (t : Piece s) : (Fin s → ℕ × ℕ) → ℤ :=
  t.G.partition t.rule t.leg
public structure Bounds (t : Piece s) (K M L H w : ℕ) : Prop where
  lower : -(L:ℤ)*w ≤ t.e
  upper : t.e ≤ ((H:ℤ)+M)*w
  wide (v : Fin t.n) : (t.rule v).Small (1000*(K+1)*w)
  narrow : (-(L:ℤ)+M)*w < t.e → t.e < H*w → ∀ v, (t.rule v).Small (1000*w)
end Piece
public def CanExpand {flavor : Flavor} [Working flavor] (K M L H w : ℕ) : Prop :=
  ∀ {V : Type} [Finite V] (_ : Nat.card V ≤ K)
    (G : Map V) (r : V → LocalRule) (_ : ∀ v, (r v).Small w)
    {s : ℕ} (_ : 0 < s)
    (leg : Fin s → Dart V)
    (_ : Function.Injective leg)
    (_ : ∀ i, G.flip (leg i) = leg i),
    ∃ (c : ℕ) (t : Fin c → Piece s),
      c ≤ 2^(2*w) ∧
      (∀ i, (t i).Bounds K M L H w) ∧
      ∀ x : Fin s → ℕ × ℕ, Expands (G.partition r leg x)
        (fun i => (t i).e) (fun i => (t i).eval x)
end Patch
public def PatchRule {flavor : Flavor} [Working flavor] : Prop :=
  ∀ K : ℕ, ∃ M : ℕ, 0 < M ∧
    ∀ L H : ℕ, 2*M < L → 2*M < H →
      ∀ᶠ w in Filter.atTop, Patch.CanExpand K M L H w
public def CrossingImpliesPatch : Prop :=
  CrossingRule → PatchRule
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorProgress
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
variable {V I : Type}
public structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v
theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _
theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]
    exact .refl _
variable [DecidableEq I] [Fintype V]
public def vol (p : V → I) (i : I) : ℕ := ∑ v, if p v = i then 1 else 0
public def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0
variable {G : Map V} {n p : V → I}
theorem vol_card (p : V → I) (i) : vol p i = Nat.card {v // p v = i} := by
  simp [vol, Nat.card_eq_fintype_card, Fintype.card_subtype]
theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩
theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => if_neg (not_exists.mp hn d)
  omega
variable [Fintype I]
public def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j
public def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i
public structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i
variable {f : I → I} {Q : ℕ}
theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi
theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y
    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩
theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [if_pos hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]
theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)
theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp
theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]
theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]
theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1
theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl
theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add
  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp
theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [if_pos ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [if_neg ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega
omit [DecidableEq I] in
private theorem layer (m : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ m) :
    ∑ i, a i = ∑ t ∈ range m, (univ.filter fun i => t < a i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [←card_filter]
  have : (range m).filter (· < a i) = range (a i) := by
    ext
    simp only [mem_filter, mem_range]
    exact and_iff_right_of_imp (fun e => lt_of_lt_of_le e (ha i))
  rw [this, card_range]
theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]
  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)
theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp
theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [if_neg e, add_zero]
    split <;> omega
theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [if_neg hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, if_neg hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le
  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega
private theorem decay (x : ℕ → ℕ) (F b : ℕ)
    (h : ∀ i < 4096 * b, x i + 4096 * x (i+1) ≤ 4096 * x i + F) :
    2^b * (x (4096 * b) - F) ≤ x 0 := by
  let y := fun i => x i - F
  have hy (i) (hi : i < 4096 * b) :
      y i + 4096 * y (i+1) ≤ 4096 * y i := by
    have := h i hi
    dsimp [y]
    omega
  have iter (j i) (hij : j + i ≤ 4096 * b) :
      i * y (j+i) + 4096 * y (j+i) ≤ 4096 * y j := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := hy (j+i) (by omega)
      have mono := Nat.mul_le_mul_left i
        (show y (j+i+1) ≤ y (j+i) by omega)
      specialize ih (by omega)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      omega
  suffices ∀ b' ≤ b, 2^b' * y (4096*b') ≤ x 0 from this b le_rfl
  intro b' hb'
  induction b' with
  | zero => simp [y]
  | succ b' ih =>
    rw [pow_succ, mul_assoc, Nat.mul_succ]
    refine le_trans (Nat.mul_le_mul_left _ ?_) (ih (by omega))
    have := iter (4096*b') 4096 (by omega)
    omega
theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)
  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorTree
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
variable {I V : Type}
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dif_pos hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)
namespace Parent
variable {M : ℕ}
public abbrev Label (M : ℕ) := Fin M × Port
public def depth (c : Label M) : ℕ := c.1.val
public def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)
public def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)
variable {G : Map V} {root : V → Bool} {p : V → Label M}
public inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)
theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl
theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e
theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩
theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm
theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)
theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)
theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)
theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))
  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩
public abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2
public def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2
public instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance
theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]
theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)
theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))
public def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0
public def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i
variable {s wt : V → ℕ}
theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl
theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)
theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, if_pos hc] at single
  exact single.trans (Nat.le_add_left ..)
theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v
public def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0
public def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i
theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (if_pos e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])
variable {n : V → ℕ}
theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v
theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega
theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, if_neg hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, if_pos hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega
theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er
  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt
public abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u
theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)
variable {t u : ℕ}
public def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0
public def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i
public def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2
public def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)
theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩
theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2
theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)
  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))
public def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v
public def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩
end Parent
end Separator
theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Jobs
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
open Classical
open scoped BigOperators
namespace Jobs
variable {Key Row Job : Type*}
section grouping
public def fiber (tag : Row → Key) : Multiset Row →+ Key → Multiset Row where
  toFun s k := s.filter (tag · = k)
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp
public def total {A : Type*} [AddCommMonoid A] (f : Row → A) : Multiset Row →+ A where
  toFun s := (s.map f).sum
  map_zero' := by simp
  map_add' := by simp
variable (tag : Row → Key)
theorem mem_fiber {r : Row} {s : Multiset Row} {k : Key} :
    r ∈ fiber tag s k ↔ r ∈ s ∧ tag r = k := Multiset.mem_filter
theorem fiber_injective : Function.Injective (fiber tag) := by
  intro x y h
  ext r
  have := congrArg (Multiset.count r) (congrFun h (tag r))
  simpa [fiber, Multiset.count_filter] using this
theorem fiber_pure {s : Multiset Row} {k : Key} (hs : ∀ r ∈ s, tag r = k) (k' : Key) :
    fiber tag s k' = if k = k' then s else 0 := by
  split
  · subst k'; exact Multiset.filter_eq_self.mpr hs
  · apply Multiset.eq_zero_of_forall_notMem
    intro r hr
    obtain ⟨hr, hr'⟩ := (mem_fiber tag).mp hr
    exact absurd ((hs r hr).symm.trans hr') ‹_›
theorem fiber_sum {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) :
    fiber tag (∑ i, f i) k = ∑ i, if key i = k then f i else 0 := by
  simp only [map_sum, Finset.sum_apply, fiber_pure tag (hk _)]
theorem fiber_sum_hit {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (hinj : Function.Injective key) (i : I) :
    fiber tag (∑ i, f i) (key i) = f i := by
  simp [fiber_sum tag f key hk, hinj.eq_iff]
theorem fiber_sum_miss {I : Type*} [Fintype I] (f : I → Multiset Row) (key : I → Key)
    (hk : ∀ i r, r ∈ f i → tag r = key i) (k : Key) (h : ∀ i, key i ≠ k) :
    fiber tag (∑ i, f i) k = 0 := by
  simp [fiber_sum tag f key hk, h]
end grouping
public def Distinct (key : Job → Key) (p : Finset Job) : Prop :=
  Function.Injective (fun i : p => key i.val)
public abbrev Choices (State : Job → Type*) (p : Finset Job) :=
  (j : p) → State j.val
public def aggregate {State : Job → Type*} (emit : (j : Job) → State j → Multiset Row)
    (p : Finset Job) (c : Choices State p) : Multiset Row :=
  ∑ j : p, emit j.val (c j)
variable {State : Job → Type*}
public structure Faithful (key : Job → Key) (tag : Row → Key)
    (emit : (j : Job) → State j → Multiset Row) : Prop where
  tagged : ∀ j s r, r ∈ emit j s → tag r = key j
  ne : ∀ j s, emit j s ≠ 0
  separates : ∀ j j' s s', emit j s = emit j' s' → j = j'
  inj : ∀ j, Function.Injective (emit j)
namespace Faithful
variable {key : Job → Key} {tag : Row → Key}
  {emit : (j : Job) → State j → Multiset Row}
variable (h : Faithful key tag emit)
include h
theorem read {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : p) :
    fiber tag (aggregate emit p c) (key j.val) = emit j.val (c j) :=
  fiber_sum_hit tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) hp j
theorem read_miss (p : Finset Job) (c : Choices State p) (k : Key)
    (hk : ∀ j : p, key j.val ≠ k) :
    fiber tag (aggregate emit p c) k = 0 :=
  fiber_sum_miss tag (fun i : p => emit _ (c i)) _ (fun _ => h.tagged _ _) k hk
theorem detects {p : Finset Job} (hp : Distinct key p) (c : Choices State p) (j : Job) :
    j ∈ p ↔ ∃ s, fiber tag (aggregate emit p c) (key j) = emit j s := by
  refine ⟨fun hj => ⟨_, h.read hp c ⟨j,hj⟩⟩, ?_⟩
  rintro ⟨s,hs⟩
  by_cases hk : ∃ i : p, key i.val = key j
  · obtain ⟨i,hi⟩ := hk
    rw [← hi, h.read hp] at hs
    exact h.separates _ _ _ _ hs ▸ i.property
  · rw [h.read_miss p c (key j) (not_exists.mp hk)] at hs
    exact absurd hs.symm (h.ne j s)
theorem profile_eq {p q : Finset Job} {c : Choices State p} {d : Choices State q}
    (hp : Distinct key p) (hq : Distinct key q)
    (he : aggregate emit p c = aggregate emit q d) : p = q := by
  ext j
  rw [h.detects hp c, h.detects hq d, he]
theorem choices_inj {p : Finset Job} (hp : Distinct key p) :
    Function.Injective (aggregate emit p) := by
  intro c d he
  funext j
  apply h.inj
  rw [← h.read hp, ← h.read hp, he]
theorem realizes [Finite Job] (m : Multiset Row)
    (hm : ∀ k, fiber tag m k ≠ 0 → ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k) :
    ∃ p : Finset Job, Distinct key p ∧ ∃ c : Choices State p, aggregate emit p c = m := by
  let := Fintype.ofFinite Job
  let p := Finset.univ.filter fun j => ∃ s, emit j s = fiber tag m (key j)
  have hj (j : p) := (Finset.mem_filter.mp j.property).2
  choose c hc using hj
  have hp : Distinct key p := by
    intro i j he
    apply Subtype.ext
    apply h.separates _ _ (c i) (c j)
    rw [hc, hc, show key i.val = _ from he]
  refine ⟨p,hp,c,fiber_injective tag ?_⟩
  funext k
  by_cases hk : ∃ i : p, key i.val = k
  · obtain ⟨i,rfl⟩ := hk
    exact (h.read hp c i).trans (hc i)
  · rw [h.read_miss p c k (not_exists.mp hk)]
    symm; by_contra hm'
    obtain ⟨j,rfl,hj'⟩ := hm k hm'
    exact hk ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩⟩, rfl⟩
theorem tally [Finite Job] [∀ j, Finite (State j)] {R : Type*} [AddCommMonoid R]
    (f : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (inner : (p : Finset Job) → Choices State p → Prop)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c,
      valid (aggregate emit p c) ↔ outer p ∧ inner p c) :
    ∑ᶠ m : {m // valid m}, f m.val =
      ∑ᶠ p : {p // outer p}, ∑ᶠ c : {c // inner p.val c}, f (aggregate emit p.val c.val) := by
  let P := {p // outer p}
  let C (p : P) := {c // inner p.val c}
  let pack (x : Σ p, C p) : {m // valid m} :=
    ⟨aggregate emit x.1.val x.2.val,
      (test _ (distinct _ x.1.property) _).mpr ⟨x.1.property, x.2.property⟩⟩
  have bij : Function.Bijective pack := by
    constructor
    · rintro ⟨p,c⟩ ⟨q,d⟩ e
      have e' : aggregate emit p.val c.val = aggregate emit q.val d.val :=
        congrArg Subtype.val e
      have hp := distinct _ p.property
      have : p = q := Subtype.ext (h.profile_eq hp (distinct _ q.property) e')
      subst q
      have : c = d := Subtype.ext (h.choices_inj hp e')
      subst d; rfl
    · rintro ⟨m,hm⟩
      obtain ⟨p,hp,c,rfl⟩ := h.realizes m (localize m hm)
      obtain ⟨o,i⟩ := (test p hp c).mp hm
      exact ⟨⟨⟨p,o⟩,⟨c,i⟩⟩,rfl⟩
  refine (finsum_comp_equiv (f := fun m => f m.val) (Equiv.ofBijective pack bij)).symm.trans ?_
  let := Fintype.ofFinite Job
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.sum_sigma]
  rfl
theorem tally_prod [Finite Job] [∀ j, Finite (State j)] {R : Type*} [CommSemiring R]
    (wt : Multiset Row → R)
    (valid : Multiset Row → Prop)
    (outer : Finset Job → Prop)
    (factor : Finset Job → R)
    (weight : (j : Job) → State j → R)
    (localize : ∀ m, valid m → ∀ k, fiber tag m k ≠ 0 →
      ∃ j, key j = k ∧ ∃ s, emit j s = fiber tag m k)
    (distinct : ∀ p, outer p → Distinct key p)
    (test : ∀ p, Distinct key p → ∀ c, valid (aggregate emit p c) ↔ outer p)
    (wt_agg : ∀ p c, wt (aggregate emit p c) = factor p * ∏ j : p, weight j.val (c j)) :
    ∑ᶠ m : {m // valid m}, wt m.val =
      ∑ᶠ p : {p // outer p}, factor p.val * ∏ j : p.val, ∑ᶠ s, weight j.val s := by
  rw [h.tally wt valid outer (fun _ _ => True) localize distinct (by simpa)]
  apply finsum_congr
  intro p
  simp only [wt_agg]
  let (j : Job) := Fintype.ofFinite (State j)
  simp only [finsum_eq_sum_of_fintype]
  rw [Fintype.prod_sum, Finset.mul_sum]
  exact (Equiv.subtypeUnivEquiv (fun _ => trivial)).sum_comp
    (fun c : Choices State p.val => factor p.val * ∏ j : p.val, weight j.val (c j))
end Faithful
end Jobs
namespace Recut
public structure Capsule (Key Packet : Type*) (bound : ℕ) where
  key : Key
  index : Fin bound
  packets : Fin (index.val+1) → Packet
namespace Capsule
variable {Key Packet : Type*} {b : ℕ}
public abbrev Slots (C : Capsule Key Packet b) := Fin (C.index.val+1)
public abbrev length (C : Capsule Key Packet b) := C.index.val+1
public abbrev volume (p : Finset (Capsule Key Packet b)) := ∑ j : p, j.val.length
public instance [Finite Key] [Finite Packet] : Finite (Capsule Key Packet b) :=
  Finite.of_injective
    (β := Key × Σ i : Fin b, Fin (i.val+1) → Packet)
    (fun C => (C.key,⟨C.index,C.packets⟩))
    (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; cases h; rfl)
public def serialize (C : Capsule Key Packet b) : Multiset (Key × Fin b × Packet) :=
  ∑ i : C.Slots, {(C.key,i.castLE C.index.isLt,C.packets i)}
theorem mem_serialize (C : Capsule Key Packet b) (r : Key × Fin b × Packet) :
    r ∈ C.serialize ↔ ∃ i : C.Slots, r = (C.key,i.castLE C.index.isLt,C.packets i) := by
  simp [serialize, Multiset.mem_sum]
theorem serialize_card (C : Capsule Key Packet b) : C.serialize.card = C.length := by
  simp [serialize, Multiset.card_sum, Slots, length]
theorem serialize_inj : Function.Injective (serialize : Capsule Key Packet b → _) := by
  rintro ⟨k,i,v⟩ ⟨l,j,w⟩ he
  have : i = j := by
    have h := congrArg Multiset.card he
    rw [serialize_card, serialize_card] at h
    exact Fin.ext (Nat.succ.inj h)
  subst j
  have step (r : Fin (i.val+1)) : k = l ∧ v r = w r := by
    have h : (k,r.castLE i.isLt,v r) ∈ serialize ⟨k,i,v⟩ :=
      (mem_serialize _ _).mpr ⟨r,rfl⟩
    rw [he, mem_serialize] at h
    obtain ⟨s, hs⟩ := h
    have hr : r = s := Fin.ext (congrArg (fun a => a.2.1.val) hs)
    subst s
    exact ⟨congrArg Prod.fst hs, congrArg (fun a => a.2.2) hs⟩
  have := (step 0).1
  have : v = w := funext fun r => (step r).2
  subst l w; rfl
theorem profile_bound [Finite Key] [Finite Packet]
    (P : Finset (Capsule Key Packet b) → Prop) (t : ℕ)
    (hd : ∀ p, P p → Jobs.Distinct key p)
    (hv : ∀ p, P p → volume p ≤ t) :
    Nat.card {p // P p} ≤ (Nat.card Key * (b * Nat.card Packet) + 1)^t := by
  let emit := fun (C : Capsule Key Packet b) (_ : Unit) => C.serialize
  have hf : Jobs.Faithful key Prod.fst emit := by
    constructor
    · intro C _ r hr; obtain ⟨_,rfl⟩ := (mem_serialize C r).mp hr; rfl
    · intro C _ hc
      have := serialize_card C
      rw [show C.serialize = 0 from hc, Multiset.card_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    · exact fun _ _ _ _ he => serialize_inj he
    · intro; exact fun _ _ _ => Subsingleton.elim ..
  let target := {m : Multiset (Key × Fin b × Packet) // m.card ≤ t}
  let : Finite target := Multiset.finite_of_cardBound t (fun _ h => h)
  let enc (p : {p // P p}) : target :=
    ⟨Jobs.aggregate emit p.val (fun _ => ()), by
      simpa only [Jobs.aggregate, emit, Multiset.card_sum, serialize_card] using hv p.val p.property⟩
  have hi : Function.Injective enc := by
    intro p q he
    exact Subtype.ext (hf.profile_eq (hd _ p.property) (hd _ q.property)
      (c := fun _ => ()) (d := fun _ => ())
      (congrArg (fun x : target => x.val) he))
  refine (Nat.card_le_card_of_injective enc hi).trans ?_
  have h : Nat.card target ≤ (Nat.card (Key × Fin b × Packet) + 1)^t :=
    Multiset.card_of_cardBound t (fun _ h => h)
  simpa only [Nat.card_prod, Nat.card_fin] using h
end Capsule
variable {I α : Type*} [Fintype I]
public def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})
theorem mem_contents (v : I → Option α) (a : α) :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents, Multiset.mem_sum, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  cases v i <;> simp [eq_comm]
theorem contents_equiv {I' : Type*} [Fintype I'] (e : I' ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v := by
  unfold contents
  exact e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))
theorem card_contents_le (v : I → Option α) :
    (contents v).card ≤ Fintype.card I := by
  rw [contents, Multiset.card_sum]
  apply (Finset.sum_le_sum (g := fun _ => 1) ?_).trans
  · simp
  intro i _
  cases v i <;> simp
theorem total_contents {A : Type*} [AddCommMonoid A] (f : α → A) (v : I → Option α) :
    Jobs.total f (contents v) = ∑ i, (v i).elim 0 f := by
  rw [contents, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases v i with
  | none => simp [Jobs.total]
  | some a => change (Multiset.map f {a}).sum = f a; simp
theorem prod_contents {A : Type*} [CommMonoid A] (f : α → A) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f := by
  exact total_contents (A := Additive A) f v
theorem sum_eq_of_contents_eq {v w : I → Option α} (he : contents v = contents w)
    {A : Type*} [AddCommGroup A] (f : Option α → A) :
    ∑ i, f (v i) = ∑ i, f (w i) := by
  let g (x : α) := f (some x) - f none
  have h (u : I → Option α) :
      (∑ i, f (u i)) - ∑ _ : I, f none = Jobs.total g (contents u) := by
    rw [total_contents, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases u i <;> simp [g]
  exact sub_left_inj.mp ((h v).trans (by rw [he, h]))
variable [LinearOrder I] [LinearOrder (Option α)]
theorem contents_inj_aux {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) (i : I) : w i ≤ v i := by
  by_contra! hi
  let f (x : Option α) : ℤ := if v i < x then 1 else 0
  suffices ∑ j, f (v j) < ∑ j, f (w j) by
    rw [sum_eq_of_contents_eq he] at this
    exact lt_irrefl _ this
  apply Finset.sum_lt_sum
  · intro j _
    cases le_total j i with
    | inl h =>
      simp only [f, if_neg (not_lt_of_ge (hv h))]
      split <;> decide
    | inr h =>
      simp only [f, if_pos (hi.trans_le (hw h))]
      split <;> decide
  · exact ⟨i, Finset.mem_univ _, by simp [f, hi]⟩
theorem contents_inj {v w : I → Option α} (hv : Monotone v) (hw : Monotone w)
    (he : contents v = contents w) : v = w :=
  funext fun i => le_antisymm (contents_inj_aux hw hv he.symm i) (contents_inj_aux hv hw he i)
omit [LinearOrder (Option α)] in
private theorem exists_contents_eq_aux (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none, by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,hv⟩ := ih n (by omega)
      refine ⟨Fin.cons (some a) v, ?_⟩
      rw [← hv]
      simp [contents, Fin.sum_univ_succ]
theorem exists_contents_eq (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone v ∧ contents v = m := by
  obtain ⟨v,hv⟩ := exists_contents_eq_aux m _ h
  let e := (Fintype.orderIsoFinOfCardEq I rfl).symm
  let t := Tuple.sort v
  refine ⟨(v ∘ t) ∘ e.toEquiv, (Tuple.monotone_sort v).comp e.monotone, ?_⟩
  rw [contents_equiv, contents_equiv, hv]
end Recut
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SoupFast
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
open Classical
public def postAt {C : Type*} (c : C) (z : ℤ) : C → ℤ :=
  fun x => if x = c then z else 0
theorem postAt_apply {C : Type*} (a b : C) (z : ℤ) :
    postAt a z b = if b = a then z else 0 := rfl
@[simp] theorem postAt_zero {C : Type*} (a : C) : postAt a 0 = 0 := by
  ext; simp [postAt]
public def load {C : Type*} (q : C → ℤ) := Nat.card {a // q a ≠ 0}
namespace Codec
variable {C : Type} {σ : Type}
public structure Emissions (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) (I : Type) [Fintype I] where
  dst : I → σ → C
  amount : I → σ → ℤ
  dst_easy : ∀ i, c.Easy w S k (dst i)
  amount_easy : ∀ i, Digits w S k (amount i)
  small : ∀ i x, (amount i x).natAbs ≤ 2 ^ k
  spec : ∀ x, charge x = ∑ i, postAt (dst i x) (amount i x)
public def Emits (c : Codec C) (w : ℕ) (S : Signals σ) (k : ℕ)
    (charge : σ → C → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    Nonempty (c.Emissions w S k charge I)
end Codec
namespace Soup
variable {s : Scale}
public def inputCodec (s : Scale) : Codec (s.pid × Bool) :=
  (Codec.word (Fin s.L)).prod Codec.bool
public structure FastData (A : Soup s) (w k : ℕ) where
  row : Codec A.Row
  key : Codec A.Key
  coord : Codec A.Coord
  row_fast : row.Fast w k
  key_fast : key.Fast w k
  coord_fast : coord.Fast w k
  key_easy : key.Easy w row.src k A.key
  threshold_easy : Bit w coord.src k A.threshold
  weight_easy : Digits w row.src k A.weight
  exp_small : ∀ r, (A.exp r).natAbs ≤ 2 ^ k
  exp_easy : Digits w row.src k A.exp
  charge_emits : coord.Emits w row.src k A.charge
  ext_emits : coord.Emits w (inputCodec s).src k (fun p => A.extCharge p.1 p.2)
public def Fast (A : Soup s) (w k : ℕ) : Prop := Nonempty (A.FastData w k)
public def FastA (A : Soup s) : Prop := A.Fast (s.B 1000) (s.B (10^200))
public def FastB (A : Soup s) : Prop := A.Fast (s.B 30000) (s.B (10^600))
end Soup
public def PhaseB : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ A : Soup s, A.SmallA → A.FastA →
      ∃ B : Soup s, B.SmallB ∧ B.FastB ∧ ∀ x, Near (1/4) (A.val x) (B.val x)
namespace Codec
variable {σ C : Type} {c : Codec C} {S : Signals σ}
  {w k : ℕ} {q : σ → C → ℤ}
namespace Emissions
variable {I : Type} [Fintype I]
theorem emits (r : c.Emissions w S k q I) (h : Fintype.card I ≤ k) :
    c.Emits w S k q :=
  ⟨I, _, h, ⟨r⟩⟩
theorem apply (r : c.Emissions w S k q I) (x : σ) (b : C) :
    q x b = ∑ i, if b = r.dst i x then r.amount i x else 0 := by
  conv => lhs; rw [r.spec x]
  rw [Finset.sum_apply]
  rfl
theorem hit (r : c.Emissions w S k q I) {x : σ} {a : C} (ha : q x a ≠ 0) :
    ∃ i, a = r.dst i x := by
  by_contra hn
  apply ha
  exact (r.apply x a).trans (Finset.sum_eq_zero (fun i _ => if_neg (not_exists.mp hn i)))
public def mono (r : c.Emissions w S k q I) {k'} (h : k ≤ k') :
    c.Emissions w S k' q I where
  dst := r.dst
  amount := r.amount
  dst_easy i := (r.dst_easy i).mono h
  amount_easy i := (r.amount_easy i).mono h
  small i x := (r.small i x).trans (Nat.pow_le_pow_right (by decide) h)
  spec := r.spec
public def idle (a : C) : c.Emissions w S k (fun _ => 0) I where
  dst _ _ := a
  amount _ _ := 0
  dst_easy _ := .const _
  amount_easy _ := .const _
  small _ _ := Nat.zero_le _
  spec _ := by simp
public def add (r : c.Emissions w S k q I)
    {J : Type} [Fintype J] {q'} (r' : c.Emissions w S k q' J) :
    c.Emissions w S k (fun x => q x + q' x) (I ⊕ J) where
  dst := Sum.elim r.dst r'.dst
  amount := Sum.elim r.amount r'.amount
  dst_easy
    | .inl i => r.dst_easy i
    | .inr j => r'.dst_easy j
  amount_easy
    | .inl i => r.amount_easy i
    | .inr j => r'.amount_easy j
  small
    | .inl i => r.small i
    | .inr j => r'.small j
  spec x := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (r.spec x) (r'.spec x)
public def reindex (r : c.Emissions w S k q I) {J : Type} [Fintype J] (e : J ≃ I) :
    c.Emissions w S k q J where
  dst j := r.dst (e j)
  amount j := r.amount (e j)
  dst_easy j := r.dst_easy (e j)
  amount_easy j := r.amount_easy (e j)
  small j := r.small (e j)
  spec x := (r.spec x).trans
    (e.sum_comp (fun i => postAt (r.dst i x) (r.amount i x))).symm
end Emissions
namespace Emits
theorem congr (h : c.Emits w S k q) {q'} (he : ∀ x b, q x b = q' x b) :
    c.Emits w S k q' := by
  have : q = q' := funext fun x => funext (he x)
  exact this ▸ h
theorem mono (h : c.Emits w S k q) {k'} (hk : k ≤ k') :
    c.Emits w S k' q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact (r.mono hk).emits (hI.trans hk)
theorem widen (h : c.Emits w S k q) {w'} (hw : w ≤ w') :
    c.Emits w' S k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).widen hw
    amount_easy i := (r.amount_easy i).widen hw
  }⟩⟩
theorem more (h : c.Emits w S k q) {S'} (hs : S ⊆ S') :
    c.Emits w S' k q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  exact ⟨I,_,hI,⟨{ r with
    dst_easy i := (r.dst_easy i).more hs
    amount_easy i := (r.amount_easy i).more hs
  }⟩⟩
theorem after (h : c.Emits w S k q) {S' t} (hs : Makes w S' t S) :
    c.Emits w S' (t+k) q := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  have hk := Nat.le_add_left k t
  exact ⟨I,_,hI.trans hk,⟨{
    dst := r.dst
    amount := r.amount
    dst_easy i := (r.dst_easy i).after hs
    amount_easy i := (r.amount_easy i).after hs
    small := (r.mono hk).small
    spec := r.spec
  }⟩⟩
theorem pad [Nonempty C] (h : c.Emits w S k q) :
    Nonempty (c.Emissions w S k q (Fin k)) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  let e : Fin k ≃ I ⊕ Fin (k - Fintype.card I) :=
    Fintype.equivOfCardEq (by simp [Nat.add_sub_of_le hI])
  let r' := (r.add (Emissions.idle (Classical.ofNonempty (α := C)))).reindex e
  simpa using Nonempty.intro r'
theorem zero : c.Emits w S k (fun _ => 0) :=
  ⟨Empty,_,by simp,⟨{
    dst i := Empty.elim i
    amount i := Empty.elim i
    dst_easy i := Empty.elim i
    amount_easy i := Empty.elim i
    small i := Empty.elim i
    spec _ := by simp
  }⟩⟩
theorem add (h : c.Emits w S k q) {q' k'} (h' : c.Emits w S k' q') :
    c.Emits w S (k+k') (fun x => q x + q' x) := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  obtain ⟨J,_,hJ,⟨r'⟩⟩ := h'
  exact ((r.mono (Nat.le_add_right ..)).add (r'.mono (Nat.le_add_left ..))).emits
    (by simpa using Nat.add_le_add hI hJ)
theorem single {d : σ → C} {z : σ → ℤ} (hd : c.Easy w S k d)
    (hz : Digits w S k z) (hm : ∀ x, (z x).natAbs ≤ 2^k) (hk : 1 ≤ k) :
    c.Emits w S k (fun x => postAt (d x) (z x)) :=
  ⟨Unit,_,by simpa,⟨{
    dst _ := d
    amount _ := z
    dst_easy _ := hd
    amount_easy _ := hz
    small _ := hm
    spec _ := by simp
  }⟩⟩
theorem finset_sum {I : Type*} (s : Finset I) {t : I → ℕ} {f : I → σ → C → ℤ}
    (h : ∀ i ∈ s, c.Emits w S (t i) (f i)) :
    c.Emits w S (∑ i ∈ s, t i) (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using zero (c := c) (w := w) (S := S) (k := 0)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h _ (Finset.mem_insert_self ..)).add
      (ih fun _ hi => h _ (Finset.mem_insert_of_mem hi))
theorem sum {I : Type*} [Fintype I] {f : I → σ → C → ℤ}
    (h : ∀ i, c.Emits w S k (f i)) :
    c.Emits w S (Fintype.card I * k) (fun x => ∑ i, f i x) := by
  simpa using finset_sum Finset.univ (fun i _ => h i)
theorem dense [Fintype C]
    (hq : ∀ b, Digits w S k (fun x => q x b))
    (hm : ∀ x b, (q x b).natAbs ≤ 2^k) (hs : Fintype.card C ≤ k) :
    c.Emits w S k q :=
  ⟨C,_,hs,⟨{
    dst b _ := b
    amount b x := q x b
    dst_easy b := .const b
    amount_easy := hq
    small b x := hm x b
    spec x := by
      ext a
      simp [Finset.sum_apply, postAt_apply]
  }⟩⟩
variable {D : Type} {d : Codec D}
theorem embed (h : c.Emits w S k q)
    (send : σ → C → D) (h_inj : ∀ x, Function.Injective (send x))
    (h_easy : ∀ f : σ → C, c.Easy w S k f → d.Easy w S k (fun x => send x (f x)))
    (q' : σ → D → ℤ)
    (h_send : ∀ x a, q' x (send x a) = q x a)
    (h_zero : ∀ x b, b ∉ Set.range (send x) → q' x b = 0) :
    d.Emits w S k q' := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  refine ⟨I,_,hI,⟨{
    dst i x := send x (r.dst i x)
    amount := r.amount
    dst_easy i := h_easy _ (r.dst_easy i)
    amount_easy := r.amount_easy
    small := r.small
    spec x := ?_
  }⟩⟩
  ext b
  simp only [Finset.sum_apply, postAt_apply]
  by_cases hb : b ∈ Set.range (send x)
  · obtain ⟨a,rfl⟩ := hb
    simp only [(h_inj x).eq_iff, h_send]
    exact r.apply x a
  · rw [h_zero _ _ hb]
    symm
    exact Finset.sum_eq_zero fun _ _ => if_neg fun e => hb ⟨_,e.symm⟩
theorem inl (h : c.Emits w S k q) (d : Codec D) :
    (c.sum d).Emits w S k (fun x => Sum.elim (q x) 0) := by
  apply h.embed (fun _ => Sum.inl) (fun _ => Sum.inl_injective)
  · intro f hf
    rintro ((_|i)|j)
    · exact Bit.const true
    · exact hf i
    · exact Bit.const (d.option.val none j)
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · exact (hy ⟨_,rfl⟩).elim
    · rfl
theorem inr (h : c.Emits w S k q) (d : Codec D) :
    (d.sum c).Emits w S k (fun x => Sum.elim 0 (q x)) := by
  apply h.embed (fun _ => Sum.inr) (fun _ => Sum.inr_injective)
  · intro f hf
    rintro (j|(_|i))
    · exact Bit.const (d.option.val none j)
    · exact Bit.const true
    · exact hf i
  · exact fun _ _ => rfl
  · rintro x (y|y) hy
    · rfl
    · exact (hy ⟨_,rfl⟩).elim
theorem sumElim {q' : σ → D → ℤ} {k' : ℕ}
    (h : c.Emits w S k q) (h' : d.Emits w S k' q') :
    (c.sum d).Emits w S (k+k') (fun x => Sum.elim (q x) (q' x)) := by
  apply ((h.inl d).add (h'.inr c)).congr
  rintro x (a|b) <;> simp
theorem tag (h : c.Emits w S k q) {u : σ → D} (hu : d.Easy w S k u) :
    (d.prod c).Emits w S k (fun x a => if a.1 = u x then q x a.2 else 0) := by
  apply h.embed (fun x a => (u x,a)) (fun _ _ _ he => congrArg Prod.snd he)
  · intro f hf
    rintro (i|j)
    · exact hu i
    · exact hf j
  · simp
  · rintro x ⟨a,b⟩ hne
    exact if_neg fun he => hne ⟨b,Prod.ext he.symm rfl⟩
theorem equiv (h : c.Emits w S k q) (e : D ≃ C) :
    (c.equiv e).Emits w S k (fun x a => q x (e a)) := by
  apply h.embed (fun _ => e.symm) (fun _ => e.symm.injective)
  · intro f hf i
    change Bit _ _ _ (fun x => c.val (e (e.symm (f x))) i)
    simpa using hf i
  · simp
  · exact fun _ b h => (h (e.symm.surjective b)).elim
theorem support_bound (h : c.Emits w S k q) (x : σ) :
    load (q x) ≤ k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  choose f hf using (fun a : {a // q x a ≠ 0} => r.hit a.property)
  refine (Nat.card_le_card_of_injective f ?_).trans (by simpa)
  intro a b he
  exact Subtype.ext (by rw [hf a, hf b, he])
theorem bound (h : c.Emits w S k q) (x : σ) (a : C) :
    (q x a).natAbs ≤ k * 2^k := by
  obtain ⟨I,_,hI,⟨r⟩⟩ := h
  conv => lhs; rw [r.apply x a]
  exact (Int.natAbs_sum_le ..).trans ((Finset.sum_le_sum (g := fun _ => 2^k) (by
    intro i _
    split
    · exact r.small i x
    · exact Nat.zero_le _
    )).trans (by simpa using Nat.mul_le_mul_right (2^k) hI))
end Emits
end Codec
section support
variable {C D : Type*}
theorem load_eq_sum [Fintype C] (q : C → ℤ) :
    load q = ∑ a, if q a ≠ 0 then 1 else 0 := by
  rw [load, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp
variable [Finite C]
theorem load_le_card (q : C → ℤ) : load q ≤ Nat.card C :=
  Nat.card_le_card_of_injective _ Subtype.val_injective
theorem load_pos_iff (q : C → ℤ) : 0 < load q ↔ ∃ a, q a ≠ 0 := by
  rw [load, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨a,h⟩⟩,_⟩ => ⟨a,h⟩, fun ⟨a,h⟩ => ⟨⟨⟨a,h⟩⟩,inferInstance⟩⟩
theorem load_zero : load (0 : C → ℤ) = 0 := by
  let := Fintype.ofFinite C
  simp [load_eq_sum]
theorem load_mono {q q' : C → ℤ} (h : ∀ a, q' a = 0 → q a = 0) :
    load q ≤ load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases ha : q' a = 0
  · simp [ha, h a ha]
  · rw [if_pos ha]
    split <;> decide
theorem load_neg (q : C → ℤ) : load (-q) = load q :=
  le_antisymm (load_mono (by simp)) (load_mono (by simp))
theorem load_add_le (q q' : C → ℤ) : load (q+q') ≤ load q + load q' := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, load_eq_sum, load_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.add_apply]
  split_ifs <;> omega
theorem load_finset_sum_le (s : Finset D) (q : D → C → ℤ) :
    load (∑ i ∈ s, q i) ≤ ∑ i ∈ s, load (q i) := by
  induction s using Finset.induction_on with
  | empty => simp [load_zero]
  | @insert _ _ hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_postAt_le (a : C) (z : ℤ) : load (postAt a z) ≤ 1 := by
  let := Fintype.ofFinite C
  rw [load_eq_sum, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
  · split <;> decide
  · intro b _ hb
    simp [postAt, hb]
theorem load_multiset_sum_le (m : Multiset D) (q : D → C → ℤ) :
    load (m.map q).sum ≤ (m.map (load <| q ·)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [load_zero]
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (load_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem load_sum_elim [Finite D] (q : C → ℤ) (q' : D → ℤ) :
    load (Sum.elim q q') = load q + load q' := by
  let := Fintype.ofFinite C
  let := Fintype.ofFinite D
  simp only [load_eq_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl
theorem load_prod [Fintype D] (q : D × C → ℤ) :
    load q = ∑ i, load (fun a => q (i,a)) := by
  let := Fintype.ofFinite C
  simp [load_eq_sum, Fintype.sum_prod_type]
end support
namespace Soup.FastData
variable {s : Scale} {A : Soup s} {w k : ℕ}
public def mono (d : A.FastData w k) {w' k'} (hw : w ≤ w') (hk : k ≤ k') : A.FastData w' k' :=
  { row := d.row, coord := d.coord, key := d.key
    row_fast := (d.row_fast.widen hw).mono hk
    key_fast := (d.key_fast.widen hw).mono hk
    coord_fast := (d.coord_fast.widen hw).mono hk
    key_easy := (d.key_easy.widen hw).mono hk
    threshold_easy := (d.threshold_easy.widen hw).mono hk
    weight_easy := (d.weight_easy.widen hw).mono hk
    exp_small := fun r => (d.exp_small r).trans (Nat.pow_le_pow_right (by decide) hk)
    exp_easy := (d.exp_easy.widen hw).mono hk
    charge_emits := (d.charge_emits.widen hw).mono hk
    ext_emits := (d.ext_emits.widen hw).mono hk }
theorem load_charges (d : A.FastData w k) (m : Multiset A.Row) :
    load (A.charges m) ≤ m.card * k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges, load_zero]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ k]
    exact (load_add_le _ _).trans (Nat.add_le_add (d.charge_emits.support_bound r) ih)
theorem charges_bound (d : A.FastData w k) (m : Multiset A.Row) (a : A.Coord) :
    (A.charges m a).natAbs ≤ m.card * (k * 2^k) := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r m ih =>
    rw [Soup.charges, Multiset.map_cons, Multiset.sum_cons, Pi.add_apply,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (k * 2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.charge_emits.bound r a) ih)
theorem exponent_bound (d : A.FastData w k) (m : Multiset A.Row) :
    (A.exponent m).natAbs ≤ m.card * 2^k := by
  induction m using Multiset.induction_on with
  | empty => simp [Soup.exponent]
  | cons r m ih =>
    rw [Soup.exponent, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm _ (2^k)]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (d.exp_small r) ih)
end Soup.FastData
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.WireGeometry.LogPrice
section
section
namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry
public structure LogPrice (S : Type) where
  val : ∀ {X : Type} [Finite X], Layout S X → (X → ℂ) → ℝ
  d : Distance S
  penalty : ℝ
  penalty_nonneg : 0 ≤ penalty
  restriction : ∀ {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S X} {T : X → ℂ} {M : Layout S Y} {U : Y → ℂ},
    U ≠ 0 → L.Res T M U → val M U ≤ val L T
  prod : ∀ {X Y : Type} [Finite X] [Finite Y] (L : Layout S X) (M : Layout S Y)
    {T : X → ℂ} {U : Y → ℂ},
    T ≠ 0 → U ≠ 0 → val (L.prod M) (tmul T U) = val L T + val M U
  pow : ∀ {X : Type} [Finite X] (L : Layout S X) {T : X → ℂ},
    T ≠ 0 → ∀ n, val (L.pow n) (tpow T n) = n * val L T
  wire : ∀ (s t : S) (X : Type) [Finite X] [Nonempty X],
    val (Layout.wire s t X) (wire X ℂ) = d s t * bits X
  add : ∀ {X : Type} [Finite X] (L : Layout S X) {T U : X → ℂ},
    T ≠ 0 → U ≠ 0 → T + U ≠ 0 → val L (T + U) ≤ max (val L T) (val L U) + penalty
public class PriceGeometry : Prop where
  laws {S : Type} [Finite S] [Nonempty S] (P : LogPrice S) : WireLaws P.d
end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

-- Tensor.Diagonal.DiskCable
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
open Map
variable (s : Scale)
theorem neighbor_induct {P : s.pid → Prop} (p : s.pid) (base : P p)
    (step : ∀ q i, P q → P (s.neighbor q i)) (q : s.pid) : P q := by
  suffices h : ∀ (t : Finset (Fin s.L)) (q : s.pid), (∀ i ∉ t, q i = p i) → P q from
    h Finset.univ q (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro q h
    rwa [show q = p by funext i; exact h i (by simp)]
  | @insert i t _ ih =>
    intro q h
    by_cases hq : q i = p i
    · refine ih q (fun j hj => ?_)
      by_cases e : j = i
      · exact e.symm ▸ hq
      · exact h j (by simp [hj,e])
    · rw [← s.neighbor_neighbor q i]
      apply step
      apply ih
      intro j hj
      by_cases e : j = i
      · subst j
        unfold neighbor
        rw [if_pos rfl]
        revert hq
        cases q i <;> cases p i <;> simp
      · simpa [neighbor,e] using h j (by simp [hj,e])
theorem neighbor_const {α : Type*} (f : s.pid → α)
    (h : ∀ p i, f (s.neighbor p i) = f p) (p q : s.pid) : f p = f q :=
  s.neighbor_induct (P := (f p = f ·)) p rfl (fun x i ih => ih.trans (h x i).symm) q
public def cableTerm (a : ℕ) (i : Fin s.L) (j : Fin s.n) : Fin (a + s.L*s.n) :=
  Fin.natAdd a (finProdFinEquiv (i,j))
theorem cableTerm_injective (a : ℕ) :
    Function.Injective (Function.uncurry (s.cableTerm a)) :=
  (Fin.natAdd_injective ..).comp finProdFinEquiv.injective
public def cableFlip (x : Σ _p : s.pid, Fin s.L × Fin s.n) : Σ _p : s.pid, Fin s.L × Fin s.n :=
  ⟨s.neighbor x.1 x.2.1, x.2.1, x.2.2.rev⟩
theorem cableFlip_involutive : Function.Involutive s.cableFlip := by
  intro x
  simp [cableFlip,neighbor_neighbor]
variable {a : ℕ} {V : s.pid → Type}
    {G : (p : s.pid) → Map (V p)}
    {terminal : (p : s.pid) → V p → Option (Fin (a + s.L*s.n))}
    (hp : ∀ p, (G p).Panel (terminal p))
public def cableStub (p : s.pid) (ij : Fin s.L × Fin s.n) : Dart (V p) :=
  ((hp p).root (s.cableTerm a ij.1 ij.2),0)
theorem cableStub_injective (p : s.pid) : Function.Injective (s.cableStub hp p) :=
  fun _ _ e => s.cableTerm_injective a ((hp p).root_injective (congrArg Prod.fst e))
public def joinCables : Map (Sigma V) :=
  Map.join G (s.cableStub hp) (s.cableStub_injective hp) (fun p _ => (hp p).flip_root _)
    s.cableFlip s.cableFlip_involutive
theorem joinCables_flip_stub (p : s.pid) (i : Fin s.L) (j : Fin s.n) :
    (s.joinCables hp).flip (embedDart p (s.cableStub hp p (i,j))) =
      embedDart (s.neighbor p i) (s.cableStub hp (s.neighbor p i) (i,j.rev)) :=
  join_flip_stub G (s.cableStub hp) _ _ _ _ ⟨p,i,j⟩
theorem joinCables_flip_other (p : s.pid) (d : Dart (V p))
    (hd : d ∉ Set.range (s.cableStub hp p)) :
    (s.joinCables hp).flip (embedDart p d) = embedDart p ((G p).flip d) :=
  join_flip_other G (s.cableStub hp) _ _ _ _ p d hd
theorem joinCables_preconn : (s.joinCables hp).Preconn := by
  let : ∀ p, Nonempty (V p) := fun p =>
    ⟨(s.cableStub hp p (⟨0,s.L_pos⟩,⟨0,s.n_pos⟩)).1⟩
  apply (join_preconn_iff _ _ _ _ _ _ (fun p => (hp p).preconn)).mpr
  intro p
  exact s.neighbor_induct p .refl fun _ i ih => .tail ih ⟨(i,⟨0,s.n_pos⟩),rfl⟩
theorem not_mem_cableStub_iff (p : s.pid) (d : Dart (V p)) :
    d ∉ Set.range (s.cableStub hp p) ↔
    (d.2 = 0 → ∀ t, terminal p d.1 = some t → t.val < a) := by
  constructor
  · intro hd e t ht
    by_contra! ge
    let u : Fin (s.L*s.n) := ⟨t.val - a, by omega⟩
    have : t = Fin.natAdd a u := Fin.ext (Nat.add_sub_of_le ge).symm
    obtain ⟨ij,hij⟩ := finProdFinEquiv.surjective u
    refine hd ⟨ij, Prod.ext ?_ e.symm⟩
    have hroot := (hp p).eq_root ht
    rw [this, ← hij] at hroot
    exact hroot.symm
  · rintro h ⟨ij,rfl⟩
    have := h rfl _ ((hp p).terminal_root _)
    simp [cableTerm] at this
private theorem blocks_aux (l : List (List Map.Plane)) (h : ∀ m ∈ l, m.sum.1 = 0) :
    l.flatten.sum.1 = 0 ∧ area l.flatten = (l.map area).sum := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons m l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [-List.sum_flatten, area_append, wedge, h.1, h₁, h₂]
private theorem blocks {a m n : ℕ} (f : Fin (a + m*n) → Map.Plane)
    (hz : ∀ t, t.val < a → f t = 0)
    (hs : ∀ i : Fin m, ∑ j : Fin n, (f (Fin.natAdd a (finProdFinEquiv (i,j)))).1 = 0) :
    area (List.ofFn f) =
      ∑ i : Fin m, area (List.ofFn fun j : Fin n => f (Fin.natAdd a (finProdFinEquiv (i,j)))) := by
  rw [List.ofFn_add, List.ofFn_mul]
  have pre (h : a ≤ a + m*n) :
      (fun i => f (Fin.castLE h i)) = fun _ => 0 :=
    funext fun i => hz _ i.isLt
  have pair (i : Fin m) (j : Fin n) (h : i.val*n+j.val < m*n) :
      (⟨_,h⟩ : Fin (m*n)) = finProdFinEquiv (i,j) :=
    Fin.ext (by simp [Nat.add_comm, Nat.mul_comm])
  simp only [pre, List.ofFn_const, pair]
  rw [area_append, area_replicate_zero, List.sum_replicate, smul_zero, zero_wedge, zero_add, add_zero]
  rw [(blocks_aux _ ?_).2, List.map_ofFn, List.sum_ofFn]
  · rfl
  · intro m hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    rw [List.sum_ofFn, Prod.fst_sum]
    exact hs i
private theorem area_rev_neg {n : ℕ} (f g : Fin n → Map.Plane)
    (h : ∀ j, g j.rev = -f j) :
    area (List.ofFn g) = -area (List.ofFn f) := by
  have he : (List.ofFn g).reverse = (List.ofFn f).map (-·) := by
    apply List.ext_getElem
    · simp
    intro i h₁ h₂
    rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_map, List.getElem_ofFn, ← h]
    congr 1
    ext
    simp [Fin.rev]
    omega
  rw [← neg_neg (area (List.ofFn g)), ← area_reverse, he, area_map_neg]
theorem joinCables_limited [∀ p, Finite (V p)] : (s.joinCables hp).Limited (s.N*s.L) := by
  let d (pi : s.pid × Fin s.L) (j : Fin s.n) :=
    embedDart (V := V) pi.1 (s.cableStub hp pi.1 (pi.2,j))
  let e : (s.pid × Fin s.L) ≃ Fin (s.N*s.L) :=
    Fintype.equivFinOfCardEq (by simp [pid,N])
  let test : (Dart (Sigma V) → ℚ) →ₗ[ℚ] Fin (s.N*s.L) → ℚ := {
    toFun := fun x k => ∑ j, x (d (e.symm k) j)
    map_add' := by intros; funext; simp [Finset.sum_add_distrib]
    map_smul' := by intros; funext; simp [Finset.mul_sum]
  }
  refine ⟨test, ?_⟩
  intro u hu hk
  let row p := u ∘ embedDart p
  let atTerm (p) (t) := row p ((hp p).root t, 0)
  let cableArea p i := area (List.ofFn fun j => u (d (p,i) j))
  have tested pi : ∑ j, (u (d pi j)).1 = 0 := by
    have : ∑ j, (u (d (e.symm (e pi)) j)).1 = 0 := congrFun hk (e pi)
    rwa [e.symm_apply_apply] at this
  have cancel p i : cableArea (s.neighbor p i) i = -cableArea p i := by
    apply area_rev_neg
    intro j
    convert hu.neg (d (p,i) j) (by simp) using 1
    simp [d,s.joinCables_flip_stub]
  have pre p t (ht : t.val < a) : atTerm p t = 0 := by
    let port := ((hp p).root t, (0 : Port))
    apply hu.zero (embedDart p port) (by simp)
    have other : port ∉ Set.range (s.cableStub hp p) := by
      refine (s.not_mem_cableStub_iff ..).mpr (fun _ t' h => ?_)
      have : t = t' := Option.some.inj (((hp p).terminal_root t).symm.trans h)
      exact this ▸ ht
    rw [s.joinCables_flip_other hp p port other]
    simp [port]
  have panelArea p : totalArea (row p) = ∑ i, cableArea p i := by
    rw [(hp p).disk, List.map_ofFn]
    · exact blocks (atTerm p) (pre p) (fun i => tested (p,i))
    · constructor
      · exact fun v => hu.sum ⟨p,v⟩
      · intro port hm
        have other : port ∉ Set.range (s.cableStub hp p) := by
          rintro ⟨ij,rfl⟩
          exact hm (List.mem_ofFn.mpr ⟨s.cableTerm a ij.1 ij.2,rfl⟩)
        dsimp only [row,Function.comp_apply]
        rw [← s.joinCables_flip_other hp p port other]
        exact hu.neg _ (by simp)
  rw [totalArea_sigma]
  change ∑ p, totalArea (row p) = 0
  simp only [panelArea]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  let perm : Equiv.Perm s.pid := ⟨(s.neighbor · i),(s.neighbor · i),
    fun p => s.neighbor_neighbor p i, fun p => s.neighbor_neighbor p i⟩
  apply neg_eq_self.mp
  rw [← Finset.sum_neg_distrib]
  exact Fintype.sum_equiv perm _ _ (fun p => (cancel p i).symm)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale
end
end
end

-- Tensor.Diagonal.DiskSpec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
public class HasOpenLift : Prop where
  order {V : Type} [Finite V] (G : Map V) (conn : G.Preconn)
      (S : Dart V → Prop) (fixed : ∀ d, S d → G.flip d = d) :
    ∃ (k : ℕ) (stub : Fin k → Dart V), Function.Injective stub ∧
      (∀ d, d ∈ Set.range stub ↔ S d) ∧ G.OpenLift (List.ofFn stub)
public class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k
theorem Map.Panel.sparse [SparseGenus] {V : Type} [Finite V] {G : Map V}
    {b : ℕ} {terminal : V → Option (Fin b)} (h : G.Panel terminal) :
    G.Sparse 0 :=
  SparseGenus.sparse h.limited
public structure PanelCert (M b : ℕ) [NeZero b] where
  alphabet : Type
  finite : Finite alphabet
  card : Nat.card alphabet ≤ (M+b+2)^1000
  test : Env (Option (Fin b) × alphabet) → Prop
  name : alphabet → Fin M
  valid {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hm : Nat.card V ≤ M) (h : G.Panel terminal) :
    ∃! c : V → alphabet, ∀ v, test (G.env (fun x => (terminal x,c x)) v)
  sound {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (hr : ∃! v, terminal v = some 0)
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) :
    G.Panel terminal ∧ Function.Injective (fun v => name (c v)) ∧ Nat.card V ≤ M
  rooted {V : Type} [Finite V] (G : Map V) (terminal : V → Option (Fin b))
      (c : V → alphabet) (hc : ∀ v, test (G.env (fun x => (terminal x,c x)) v)) (v : V) :
    ∃ w, terminal w = some 0
public noncomputable instance _inst_083c_finite_1 : ∀ {M b : ℕ} [inst : NeZero.{0} b] (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert M b), Finite.{1} self.alphabet := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.PanelCert.finite
public class HasPanelCert : Prop where
  scheme (M b : ℕ) [NeZero b] : Nonempty (PanelCert M b)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.GrammarSpec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
public structure Slab (b : ℕ) where
  V : Type
  [finite : Finite V]
  G : Map V
  terminal : V → Option (Fin b)
  panel : G.Panel terminal
  rule : V → LocalRule
  bit : (v : V) → (rule v).state → Bool
public noncomputable instance _inst_2243_finite_1 : ∀ {b : ℕ} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab b), Finite.{1} self.V := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab.finite
namespace Slab
variable {b : ℕ} (s : Slab b)
public structure Small (n w : ℕ) : Prop where
  size : Nat.card s.V ≤ n
  small (v : s.V) : (s.rule v).Small w
theorem Small.mono {s : Slab b} {n w n' w' : ℕ} (h : s.Small n w)
    (hn : n ≤ n') (hw : w ≤ w') : s.Small n' w' :=
  ⟨h.size.trans hn, fun v => (h.small v).mono hw⟩
open Classical in
public def value (x : Fin b → Bool) : ℤ :=
  ∑ᶠ u : ∀ v, (s.rule v).state,
    if s.G.Match (LocalRule.messages s.rule u) ∧
        (∀ v i, s.terminal v = some i → s.bit v (u v) = x i)
    then ∏ᶠ v, (s.rule v).wt (u v)
    else 0
end Slab
namespace Grammar
public structure Tiny {b : ℕ} {D : Type} (L : Kit b D) (width height : ℕ) : Prop where
  records : Nat.card L.R ≤ 2^width
  finiteKey : Finite L.K
  alphabet : Nat.card L.K ≤ 2^width
  charge (r : L.R) (d : D) : |L.charge r d| ≤ 2^height
public structure Compression (s : Scale) (z t : ℕ) {A : Type} {b : A → ℕ}
    (S : ∀ a, Slab (b a)) where
  D : Type
  [finite : Finite D]
  dim : Nat.card D ≤ s.B 1
  costGate : CostGate D
  slope (d : D) : |costGate.slope d| ≤ 1
  limit (d : D) : |costGate.limit d| ≤ s.D
  kit (a : A) : Kit (b a) D
  tiny (a : A) : Tiny (kit a) (s.B (t+100)) (s.B 1)
  near {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0) :
      Near (err (s.N * s.B z * s.B 1))
        (cash j * ((∏ i, (S (a i)).value (x i) : ℤ) : ℝ))
        (bundleValue (fun i => kit (a i)) costGate x j)
  bounds {I : Type} [Fintype I] (a : I → A)
      (h : ∑ i, b (a i) ≤ s.N * s.B z)
      (x : ∀ i, Fin (b (a i)) → Bool) (j : ℤ) (hj : j ≤ 0)
      (c : ∀ i, (kit (a i)).Cfg (x i)) :
      let cost := ∑ i, (kit (a i)).cost (c i).rows
      costGate.Accept j cost →
        (∑ i, (c i).rows.card ≤ s.N * s.B z * s.B 1) ∧
        -(s.D:ℤ) ≤ costGate.exponent j cost ∧ costGate.exponent j cost ≤ 0
public noncomputable instance _inst_2243_finite_2 : ∀ {flavor : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Flavor} [inst : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Working flavor] {s : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale} {z t : ℕ} {A : Type} {b : A → ℕ} {S : (a : A) → OAI.NumberTheory.Transcendence.Tensor.Diagonal.Slab (b a)} (self : OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression s z t S), Finite.{1} self.D := @_root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Compression.finite
end Grammar
public def HasCompression : Prop :=
  ∀ p z t : ℕ, 100 ≤ t →
    ∃ T : ℕ, ∀ (s : Scale), T ≤ s.T →
      ∀ {A : Type} {b : A → ℕ} (S : ∀ a, Slab (b a))
        (_ : ∀ a, 0 < b a)
        (_ : ∀ a, (S a).Small (s.B p) (s.B t)),
      Nonempty (Grammar.Compression s z t S)
public def PatchImpliesCompression : Prop := PatchRule → HasCompression
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorBlock
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function Finset
namespace Block
variable {M : ℕ} {V A : Type}
public def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩
theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]
variable {G : Map V} {n p : V → Fin M}
theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩
section aggregate
variable {B : ℕ} (S : SumScheme M B)
public def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)
public def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)
theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩
variable [Fintype V]
theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i
theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm
end aggregate
public structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop
variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)
public def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s
public def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0
public def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)
public abbrev Label (A St : Type) := A × (St → S.alphabet)
public def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))
public def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)
variable {S R} {c : V → Label S A St}
theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]
theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s
variable [Fintype V]
theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dif_pos e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dif_neg e]
    exact h₀ok i
variable (S)
theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v
end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorDecision
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Finset
public abbrev Trial := Fin 1024
variable {M : ℕ}
public def Hit (fallback : Fin M) (k : Trial) (d : ℕ) (x : Fin M) (below mass : ℕ) : Prop :=
  (d = 0 → x = fallback) ∧
  (d ≠ 0 → 1024 * below ≤ k.val * d ∧ k.val * d < 1024 * (below + mass))
section histogram
variable (w : Fin M → ℕ)
public def below (x : Fin M) : ℕ := ∑ j, if j < x then w j else 0
theorem below_plus (x : Fin M) :
    below w x + w x = ∑ j, if j ≤ x then w j else 0 := by
  rw [below, show w x = ∑ j, if j = x then w j else 0 by simp, ←sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> omega
theorem below_lt {x y : Fin M} (h : x < y) : below w x + w x ≤ below w y := by
  rw [below_plus]
  exact sum_le_sum fun j _ => by split_ifs <;> omega
theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => if_neg (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi
theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => if_pos (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))
  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega
public def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose
theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩
theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t
  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega
end histogram
public def Pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) (x : Fin M) : Prop :=
  ((∀ k, ¬P k) ∧ x = i) ∨
  ∃ k, P k ∧ x = q k ∧ ∀ l, P l → k ≤ l
theorem pick (i : Fin M) (q : Trial → Fin M) (P : Trial → Prop) :
    ∃! x, Pick i q P x := by
  by_cases h : ∃ k, P k
  · obtain ⟨k, hk, min⟩ := wellFounded_lt.has_min {k | P k} h
    refine ⟨q k, .inr ⟨k, hk, rfl, fun l hl => not_lt.mp (min l hl)⟩, ?_⟩
    rintro y (⟨no, _⟩ | ⟨l, hl, rfl, min'⟩)
    · exact (no k hk).elim
    · rw [le_antisymm (min' k hk) (not_lt.mp (min l hl))]
  · have := not_exists.mp h
    simp [Pick, this]
public abbrev Before (i j : Fin M) (h h' : ℕ) := h' < h ∨ (h = h' ∧ i < j)
theorem before_wf (h : Fin M → ℕ) :
    WellFounded (fun i j => Before i j (h i) (h j)) := by
  let r i j := Before i j (h i) (h j)
  have : IsTrans _ r := ⟨by intros; unfold r Before at *; omega⟩
  have : Std.Irrefl r := ⟨by intros; unfold r Before at *; omega⟩
  exact Finite.wellFounded_of_trans_of_irrefl r
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
public def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i
public def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j
public def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)
theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec
  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)
theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)
variable {G p Q} {f : Fin M → Fin M}
theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]
theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega
theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)
theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Host
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
variable {flavor : Flavor} [Working flavor]
namespace Scale
open Codec
variable (s : Scale)
public abbrev Header := s.pid × Bool × s.Pin
public abbrev Invoc := s.Header × s.Cables
public abbrev pidCodec : Codec s.pid := word _
public abbrev pinCodec : Codec s.Pin := fin _
public abbrev headerCodec : Codec s.Header := s.pidCodec.prod (bool.prod s.pinCodec)
public abbrev cablesCodec : Codec s.Cables := pi (fun _ => word _)
public abbrev invocCodec : Codec s.Invoc := s.headerCodec.prod s.cablesCodec
end Scale
namespace Host
variable {s : Scale}
public def run (F : Host s) : s.Invoc → ℤ
  | ((p, b, i), c) => F p b i c
public structure Fast (F : Host s) : Prop where
  bound (p b i c) : |F p b i c| ≤ 1
  digits : Digits (s.B 50) s.invocCodec.src (s.B (10^1200)) F.run
end Host
public def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorRound
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator.Round
open Function Finset
variable {M : ℕ}
public abbrev Header (M : ℕ) := Fin M × Fin (M+1) × Fin (4*M+1) × (Trial → Fin M)
public def volOf (a : Header M) : ℕ := a.2.1.val
public def degOf (a : Header M) : ℕ := a.2.2.1.val
public def targetsOf (a : Header M) := a.2.2.2
public def loadOf (Q : ℕ) (a : Header M) := Q * degOf a + volOf a
public abbrev DartStat := Option (Trial ⊕ Trial ⊕ Trial)
public abbrev Stat := Option DartStat
public abbrev less (k : Trial) : DartStat := some (.inl k)
public abbrev mass (k : Trial) : DartStat := some (.inr (.inl k))
public abbrev eligible (k : Trial) : DartStat := some (.inr (.inr k))
public def counts (Q : ℕ) (i : Fin M) (a : Header M) (j : Fin M) (b : Header M) :
    DartStat → Prop
  | none => True
  | some (.inl k) => j < targetsOf a k
  | some (.inr (.inl k)) => j = targetsOf a k
  | some (.inr (.inr k)) => j = targetsOf a k ∧
      Before j i (loadOf Q b) (loadOf Q a) ∧ b.1 = j
open Classical in
public def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0
public def Check (Q : ℕ) (i : Fin M) (a : Header M) (z : Stat → ℕ) : Prop :=
  volOf a = z none ∧ degOf a = z (some none) ∧
  (∀ k, Hit i k (degOf a) (targetsOf a k)
    (z (some (less k))) (z (some (mass k)))) ∧
  Pick i (targetsOf a) (fun k => loadOf Q a < 1024 * Q * z (some (eligible k))) a.1
public def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q
variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)
public abbrev total := Block.tot (system M Q) G p (h ∘ p)
theorem totalVol (i) : total G p Q h i none = vol p i := rfl
open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl
theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]
theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl
theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [if_pos]; rfl
  · exact fun _ _ e => by rw [if_neg]; exact e
theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [if_neg]; exact fun e => hj e.1
theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl
theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))
public abbrev sums (M : ℕ) := Parent.sumScheme M 4
public abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat
public def merge (r : Label M) : Fin M := r.1.1
public def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)
variable {G p}
public def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)
variable {n : V → Fin M}
theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)
theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩
theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]
public def expn := 1028 + 30 * 3074
theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)
end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.Final
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
section
variable {flavor : Flavor} [Working flavor]
public def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)
public def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA
public def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB
theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this
end
theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.HostCodec
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Scale
open Codec
variable (s : Scale) {w : ℕ}
theorem pid_len : s.pidCodec.len = s.L := by simp [pidCodec]
theorem pin_len : s.pinCodec.len ≤ 2*s.L+1 := by
  rw [pinCodec, len_fin, Nat.clog_le_iff_le_pow (by decide)]
  rw [D, N, ← pow_mul, Nat.mul_comm s.L]
  exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
theorem header_len : s.headerCodec.len ≤ 3*s.L+2 := by
  rw [headerCodec, len_prod, len_prod, len_bool, s.pid_len]
  have := s.pin_len
  omega
theorem cables_len : s.cablesCodec.len = s.L*s.n := by simp [cablesCodec, len_pi]
theorem fast_pidCodec : s.pidCodec.Fast w s.L :=
  (fast_word _).mono (by rw [Nat.card_fin])
theorem fast_pinCodec : s.pinCodec.Fast w (s.B (10^8)) := by
  have h := s.pin_len
  rw [pinCodec, len_fin] at h
  refine (fast_fin _).mono ?_
  calc
    (Nat.clog 2 (s.D + 1) + 3) * 3 ≤ (2 * s.L + 1 + 3) * 3 := by omega
    _ = 6 * s.L + 12 := by ring
    _ ≤ 18 * s.L := by have := s.L_pos; omega
    _ ≤ s.B 1 * s.B 1000000 := Nat.mul_le_mul (s.lit_le_B (ten_pow_le_horizon (a := 2) (by decide) |>.trans' (by decide)) le_rfl) le_rfl
    _ ≤ s.B (1 + 1000000) := by rw [← s.B_add]
    _ ≤ s.B (10^8) := s.B_mono (by
      calc
        1 + 1000000 ≤ 2 * 1000000 := by omega
        _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
        _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
        _ ≤ 10^8 := ten_pow_le (by decide))
theorem fast_headerCodec : s.headerCodec.Fast w (s.B (10^9)) :=
  (s.fast_pidCodec.prod (fast_bool.prod s.fast_pinCodec)).mono (by
    have hL : s.L ≤ s.B (10^8) := s.L_le_B_ten (by decide)
    have h1 : 1 ≤ s.B (10^8) := s.B_pos _
    calc
      s.L + (1 + s.B (10^8) + 1) + 1 ≤ 5 * s.B (10^8) := by omega
      _ ≤ s.B 1 * s.B (10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 5 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + 10^8) := (s.B_add 1 (10^8)).symm
      _ ≤ s.B (10^9) := s.B_mono (le_trans (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))) (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))))
theorem fast_cablesCodec : s.cablesCodec.Fast w (s.B (peak+10^8)) :=
  (Fast.pi fun _ => fast_word _).mono (by
    simp only [Nat.card_fin]
    have hn : s.n + 1 ≤ s.B 1 * s.n := by
      have h2 := s.two_le_B (i := 1) le_rfl
      have hp := s.n_pos
      nlinarith
    calc
      s.L * (s.n + 1) ≤ s.B 1000000 * (s.B 1 * s.B peak) := Nat.mul_le_mul le_rfl hn
      _ = s.B (1000000 + (1 + peak)) := by rw [← s.B_add, ← s.B_add]
      _ ≤ s.B (peak + 10^8) := s.B_mono (by
        have h7 : 1000000 + 1 ≤ 10^8 := by
          calc
            1000000 + 1 ≤ 2 * 1000000 := by omega
            _ ≤ 2 * 10^6 := Nat.mul_le_mul_left 2 (by decide)
            _ ≤ 10^7 := mul_ten_pow_le (by decide) (by decide)
            _ ≤ 10^8 := ten_pow_le (by decide)
        calc
          1000000 + (1 + peak) = peak + (1000000 + 1) := by omega
          _ ≤ peak + 10^8 := Nat.add_le_add le_rfl h7))
theorem fast_invocCodec : s.invocCodec.Fast w (s.B (peak+10^9)) :=
  (s.fast_headerCodec.prod s.fast_cablesCodec).mono (by
    have h1 : s.B (10^9) ≤ s.B (peak + 10^8) :=
      s.B_mono ((ten_pow_le_peak (a := 9) (by decide)).trans (Nat.le_add_right _ _))
    have h2 : 1 ≤ s.B (peak + 10^8) := s.B_pos _
    calc
      s.B (10^9) + s.B (peak + 10^8) + 1 ≤ 3 * s.B (peak + 10^8) := by omega
      _ ≤ s.B 1 * s.B (peak + 10^8) := Nat.mul_le_mul_right _ (s.lit_le_B ((by decide : 3 ≤ 10 ^ 1).trans (ten_pow_le_horizon (by decide))) le_rfl)
      _ = s.B (1 + (peak + 10^8)) := (s.B_add 1 _).symm
      _ ≤ s.B (peak + 10^9) := s.B_mono (by
        have h9 : 1 + 10^8 ≤ 10^9 :=
          (Nat.add_le_add (ten_pow_pos 8) (le_refl (10^8))).trans (add_ten_pow_le (a := 8) (b := 8) (c := 9) (by decide) (by decide))
        rw [← Nat.add_assoc, Nat.add_comm 1 peak, Nat.add_assoc]
        exact Nat.add_le_add le_rfl h9))
theorem easy_neighbor {σ : Type} {S : Signals σ} {k : ℕ} {p : σ → s.pid}
    (h : s.pidCodec.Easy w S k p) (i : Fin s.L) :
    s.pidCodec.Easy w S (k+1) (fun x => s.neighbor (p x) i) := by
  intro j
  change Fin s.L at j
  exact (h j).map (fun b => if j = i then !b else b)
end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

-- Tensor.Diagonal.SeparatorConstruction
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Separator
open Function
public abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)
variable {M t : ℕ}
public def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)
public def key (r : Label M t) := r.1 (Fin.last t)
variable {V : Type} [Fintype V]
public def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)
variable (G : Map V) (n : V → Fin M)
theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by
    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK
public def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2
theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)
end Separator
open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

namespace OMA.R_mo_281938_R2_H2_R1

def H1 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus ∧
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression

def H2 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus →
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA ∧
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB

def H3 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry ∧
  OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults

def H4 : Prop :=
  OAI.NumberTheory.Transcendence.Tensor.WireGeometry.PriceGeometry →
  OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults →
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression →
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA →
  OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseB →
  OAI.NumberTheory.Transcendence.Tensor.RobustPrice

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_281938_R2.H2 :=
  by
    rintro ⟨hs, hp⟩ hb ⟨hw, hm⟩ ht
    obtain ⟨ha, hd⟩ := hb hs
    exact ht hw hm hp ha hd

end OMA.R_mo_281938_R2_H2_R1

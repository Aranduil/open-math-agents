import OMAReductions.R_bounded_cfl_inherent_ambiguity_decidable_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Every linear set is read by a finite automaton on binary digits, low digit first. The state
-- is a set of bases in a fixed box. So a finite family of linear sets which violates a Boolean
-- condition violates it inside an explicit finite box, and the test is a bounded search.

namespace OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H4
open Finset

abbrev C := List ℕ × List (List ℕ)

theorem digits {σ : Type} [Fintype σ] {d : ℕ} (φ : σ → (Fin d → ℕ) → Prop)
    (δ : (Fin d → ℕ) → σ → σ)
    (hδ : ∀ r : Fin d → ℕ, (∀ j, r j < 2) → ∀ s y, φ s (fun j => 2 * y j + r j) ↔ φ (δ r s) y)
    (s : σ) (x : Fin d → ℕ) (h : φ s x) :
    ∃ y : Fin d → ℕ, (∀ j, y j < 2 ^ (Fintype.card σ)) ∧ φ s y := by
  classical
  let S : ℕ → Finset σ := fun n =>
    univ.filter fun s => ∃ y : Fin d → ℕ, (∀ j, y j < 2 ^ n) ∧ φ s y
  have memS : ∀ n s, s ∈ S n ↔ ∃ y : Fin d → ℕ, (∀ j, y j < 2 ^ n) ∧ φ s y := by
    intro n s; simp [S]
  have mono : Monotone S := by
    intro a b hab s hs
    rw [memS] at hs ⊢
    obtain ⟨y, hy, h⟩ := hs
    exact ⟨y, fun j => (hy j).trans_le (Nat.pow_le_pow_right (by norm_num) hab), h⟩
  have step : ∀ n s, s ∈ S (n+1) ↔ ∃ r : Fin d → ℕ, (∀ j, r j < 2) ∧ δ r s ∈ S n := by
    intro n s
    constructor
    · intro hs
      obtain ⟨y, hy, h⟩ := (memS _ _).mp hs
      refine ⟨fun j => y j % 2, fun j => Nat.mod_lt _ (by norm_num), (memS _ _).mpr
        ⟨fun j => y j / 2, fun j => ?_, ?_⟩⟩
      · have := hy j
        rw [pow_succ] at this
        show y j / 2 < 2 ^ n
        omega
      · rw [← hδ _ (fun j => Nat.mod_lt _ (by norm_num))]
        convert h using 1
        funext j
        exact Nat.div_add_mod _ _
    · rintro ⟨r, hr, hs⟩
      obtain ⟨y, hy, h⟩ := (memS _ _).mp hs
      refine (memS _ _).mpr ⟨_, fun j => ?_, (hδ r hr s y).mpr h⟩
      have := hy j
      have := hr j
      rw [pow_succ]
      omega
  have stab : ∀ n, (S n).card = (S (n+1)).card → (S (n+1)).card = (S (n+2)).card := by
    intro n hn
    have e : S n = S (n+1) := Finset.eq_of_subset_of_card_le (mono n.le_succ) hn.ge
    congr 1
    ext s
    rw [step n, step (n+1), ← e]
  let m := ∑ j, x j
  have hx : s ∈ S (max m (Fintype.card σ)) := by
    refine mono (le_max_left _ _) ((memS _ _).mpr ⟨x, fun j => ?_, h⟩)
    exact (Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_lt
      Nat.lt_two_pow_self
  have ec := Nat.stabilises_of_monotone (f := fun n => (S n).card) (b := Fintype.card σ)
    (n := max m (Fintype.card σ)) (fun a b hab => Finset.card_le_card (mono hab))
    (fun n => Finset.card_le_univ _) stab (le_max_right _ _)
  have e : S (Fintype.card σ) = S (max m (Fintype.card σ)) :=
    Finset.eq_of_subset_of_card_le (mono (le_max_right _ _)) ec.le
  rw [← e] at hx
  exact (memS _ _).mp hx

def v (d : ℕ) (l : List ℕ) (i : Fin d) : ℕ := l.getD i.val 0

def Lin (d : ℕ) (c : C) : Set (Fin d → ℕ) :=
  {x | ∃ u : Fin c.2.length → ℕ, x = v d c.1 + ∑ i, u i • v d (c.2.get i)}

def e (ps : List (List ℕ)) (t j : ℕ) : ℕ := (ps.getD t []).getD j 0

lemma e_get (ps : List (List ℕ)) (t : Fin ps.length) (d : ℕ) (j : Fin d) :
    v d (ps.get t) j = e ps t j := by
  simp [v, e]

lemma sumFin (d : ℕ) (ps : List (List ℕ)) (u : ℕ → ℕ) (j : Fin d) :
    (∑ i : Fin ps.length, u i • v d (ps.get i)) j = ∑ t ∈ range ps.length, u t * e ps t j := by
  rw [Finset.sum_apply, ← Fin.sum_univ_eq_sum_range (fun t => u t * e ps t j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, e_get, smul_eq_mul]

lemma extFin {n : ℕ} (u : Fin n → ℕ) : ∃ w : ℕ → ℕ, u = fun i : Fin n => w i := by
  refine ⟨fun i => if h : i < n then u ⟨i, h⟩ else 0, ?_⟩
  funext i
  simp

lemma mem_Lin {d : ℕ} {c : C} {x : Fin d → ℕ} : x ∈ Lin d c ↔
    ∃ u : ℕ → ℕ, ∀ j : Fin d, x j = c.1.getD j 0 + ∑ t ∈ range c.2.length, u t * e c.2 t j := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ := extFin u
    refine ⟨w, fun j => ?_⟩
    rw [Pi.add_apply, sumFin]
    rfl
  · rintro ⟨u, h⟩
    refine ⟨fun i => u i, ?_⟩
    funext j
    rw [Pi.add_apply, sumFin, h]
    rfl

theorem small {ι : Type} [Fintype ι] (d M : ℕ) (P : ι → C)
    (hb : ∀ i (j : Fin d), (P i).1.getD j 0 ≤ M)
    (hr : ∀ i (j : Fin d), ∑ t ∈ range (P i).2.length, e (P i).2 t j ≤ M)
    (F : (ι → Prop) → Prop) (h : ∃ x, F fun i => x ∈ Lin d (P i)) :
    ∃ x : Fin d → ℕ, (∀ j, x j < 2 ^ (2 ^ ((M+1)^d * Fintype.card ι))) ∧
      F fun i => x ∈ Lin d (P i) := by
  classical
  let σ := ι → Set (Fin d → Fin (M+1))
  let φ : σ → (Fin d → ℕ) → Prop := fun s x => F fun i => ∃ b ∈ s i, ∃ u : ℕ → ℕ,
    ∀ j : Fin d, x j = (b j).val + ∑ t ∈ range (P i).2.length, u t * e (P i).2 t j
  let δ : (Fin d → ℕ) → σ → σ := fun r s i => {b' | ∃ b ∈ s i, ∃ t : ℕ → ℕ, (∀ m, t m < 2) ∧
    ∀ j : Fin d, 2 * (b' j).val + r j = (b j).val + ∑ m ∈ range (P i).2.length, t m * e (P i).2 m j}
  have hδ : ∀ r : Fin d → ℕ, (∀ j, r j < 2) → ∀ s y,
      φ s (fun j => 2 * y j + r j) ↔ φ (δ r s) y := by
    intro r hr2 s y
    show F _ ↔ F _
    refine iff_of_eq (congrArg F ?_)
    funext i
    apply propext
    constructor
    · rintro ⟨b, hb', u, hu⟩
      have split : ∀ j : Fin d, ∑ t ∈ range (P i).2.length, u t * e (P i).2 t j =
          (∑ t ∈ range (P i).2.length, (u t % 2) * e (P i).2 t j) +
            2 * ∑ t ∈ range (P i).2.length, (u t / 2) * e (P i).2 t j := by
        intro j
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t _ => ?_
        conv_lhs => rw [← Nat.mod_add_div (u t) 2]
        ring
      have le1 : ∀ j : Fin d, ∑ t ∈ range (P i).2.length, (u t % 2) * e (P i).2 t j ≤ M := by
        intro j
        refine le_trans (Finset.sum_le_sum fun t _ => ?_) (hr i j)
        calc _ ≤ 1 * e (P i).2 t j := Nat.mul_le_mul_right _ (by omega)
          _ = _ := one_mul _
      have key : ∀ j : Fin d, y j - ∑ t ∈ range (P i).2.length, (u t / 2) * e (P i).2 t j < M + 1 := by
        intro j
        have h1 := hu j
        have h2 := split j
        have h3 := le1 j
        have h4 := (b j).isLt
        have h5 := hr2 j
        simp only at h1
        omega
      refine ⟨fun j => ⟨_, key j⟩, ⟨b, hb', fun t => u t % 2, fun m => Nat.mod_lt _ (by norm_num),
        fun j => ?_⟩, fun t => u t / 2, fun j => ?_⟩
      · have h1 := hu j
        have h2 := split j
        have h5 := hr2 j
        simp only at h1 ⊢
        omega
      · have h1 := hu j
        have h2 := split j
        have h5 := hr2 j
        simp only at h1 ⊢
        omega
    · rintro ⟨b', ⟨b, hb', t, ht, h1⟩, u, h2⟩
      refine ⟨b, hb', fun m => t m + 2 * u m, fun j => ?_⟩
      have : ∑ m ∈ range (P i).2.length, (t m + 2 * u m) * e (P i).2 m j =
        (∑ m ∈ range (P i).2.length, t m * e (P i).2 m j) +
          2 * ∑ m ∈ range (P i).2.length, u m * e (P i).2 m j := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
      have h1 := h1 j
      have h2 := h2 j
      simp only
      omega
  let s0 : σ := fun i => {fun j => ⟨(P i).1.getD j 0, Nat.lt_succ_of_le (hb i j)⟩}
  have h0 : ∀ x, φ s0 x ↔ F fun i => x ∈ Lin d (P i) := by
    intro x
    show F _ ↔ F _
    refine iff_of_eq (congrArg F ?_)
    funext i
    apply propext
    rw [mem_Lin]
    simp [s0]
  obtain ⟨x, hx⟩ := h
  obtain ⟨y, hy, h⟩ := digits φ δ hδ s0 x ((h0 x).mpr hx)
  refine ⟨y, ?_, (h0 y).mp h⟩
  have : Fintype.card σ = 2 ^ ((M+1)^d * Fintype.card ι) := by
    simp [σ, pow_mul]
  rwa [this] at hy

open Encodable in
lemma getD_le_encode (l : List ℕ) : ∀ j, l.getD j 0 ≤ encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro j
    rw [Encodable.encode_list_cons]
    have := Nat.add_le_pair (encode a) (encode l)
    cases j with
    | zero =>
      have : encode a = a := rfl
      simp only [List.getD_cons_zero]; omega
    | succ j => simp only [List.getD_cons_succ]; have := ih j; omega

open Encodable in
lemma row_le_encode (ps : List (List ℕ)) (j : ℕ) :
    ∑ t ∈ range ps.length, e ps t j ≤ encode ps := by
  induction ps with
  | nil => simp
  | cons a l ih =>
    rw [Encodable.encode_list_cons, List.length_cons, Finset.sum_range_succ']
    have := Nat.add_le_pair (encode a) (encode l)
    have h1 := getD_le_encode a j
    have h2 : e (a :: l) 0 j = a.getD j 0 := rfl
    have h3 : ∑ t ∈ range l.length, e (a :: l) (t+1) j = ∑ t ∈ range l.length, e l t j := rfl
    omega

open Encodable in
lemma mem_encode {α : Type} [Encodable α] (l : List α) : ∀ a ∈ l, encode a ≤ encode l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a ha
    rw [Encodable.encode_list_cons]
    have := Nat.add_le_pair (encode b) (encode l)
    rcases List.mem_cons.mp ha with rfl | h
    · omega
    · have := ih a h; omega

def bnd (d : ℕ) (l : List C) : ℕ := 2 ^ (2 ^ ((Encodable.encode l + 1)^d * l.length))

theorem smallL (d : ℕ) (l : List C) (G : (C → Prop) → Prop)
    (h : ∃ x, G fun c => c ∈ l ∧ x ∈ Lin d c) :
    ∃ x : Fin d → ℕ, (∀ j, x j < bnd d l) ∧ G fun c => c ∈ l ∧ x ∈ Lin d c := by
  have key : ∀ x : Fin d → ℕ, (fun c => c ∈ l ∧ x ∈ Lin d c) =
      fun c => ∃ i : Fin l.length, l.get i = c ∧ x ∈ Lin d (l.get i) := by
    intro x
    funext c
    apply propext
    constructor
    · rintro ⟨h, hx⟩
      obtain ⟨i, rfl⟩ := List.get_of_mem h
      exact ⟨i, rfl, hx⟩
    · rintro ⟨i, rfl, hx⟩
      exact ⟨List.get_mem _ _, hx⟩
  simp only [key] at h ⊢
  have he : ∀ i, Encodable.encode (l.get i).1 + Encodable.encode (l.get i).2 ≤ Encodable.encode l := by
    intro i
    refine le_trans ?_ (mem_encode l _ (List.get_mem l i))
    exact Nat.add_le_pair _ _
  have := small d (Encodable.encode l) l.get
    (fun i j => (getD_le_encode _ _).trans (by have := he i; omega))
    (fun i j => (row_le_encode _ _).trans (by have := he i; omega))
    (fun p => G fun c => ∃ i, l.get i = c ∧ p i) h
  simpa [bnd] using this

def tup {α : Type} (l : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => (tup l n).flatMap fun t => l.map fun a => a :: t

def rs (ps : List (List ℕ)) (u : List ℕ) (j : ℕ) : ℕ :=
  ((List.range ps.length).map fun t => u.getD t 0 * e ps t j).sum

def rs1 (ps : List (List ℕ)) (j : ℕ) : ℕ :=
  ((List.range ps.length).map fun t => e ps t j).sum

def memb (N d : ℕ) (c : C) (x : List ℕ) : Prop :=
  ∃ u ∈ tup (List.range N) c.2.length, ∀ j ∈ List.range d,
    x.getD j 0 = c.1.getD j 0 + rs c.2 u j

def pairL (ps : List (List ℕ)) (i : ℕ) : List C := [(ps.getD i [], ps), ([], ps.set i [])]

def inj (d : ℕ) (ps : List (List ℕ)) : Prop :=
  ∀ i ∈ List.range ps.length, ∀ x ∈ tup (List.range (bnd d (pairL ps i))) d,
    ¬ (memb (bnd d (pairL ps i)) d (ps.getD i [], ps) x ∧
      memb (bnd d (pairL ps i)) d ([], ps.set i []) x)

def sup3 (d : ℕ) (ps : List (List ℕ)) : Prop :=
  ∀ i ∈ List.range ps.length, ∀ z ∈ tup (List.range d) 3,
    ¬ (z.getD 0 0 < z.getD 1 0) ∨ ¬ (z.getD 1 0 < z.getD 2 0) ∨
      e ps i (z.getD 0 0) = 0 ∨ e ps i (z.getD 1 0) = 0 ∨ e ps i (z.getD 2 0) = 0

def sup4 (d : ℕ) (ps : List (List ℕ)) : Prop :=
  ∀ i ∈ List.range ps.length, ∀ j ∈ List.range ps.length, ∀ z ∈ tup (List.range d) 4,
    ¬ (z.getD 0 0 < z.getD 1 0) ∨ ¬ (z.getD 1 0 < z.getD 2 0) ∨ ¬ (z.getD 2 0 < z.getD 3 0) ∨
      e ps i (z.getD 0 0) = 0 ∨ e ps j (z.getD 1 0) = 0 ∨
      e ps i (z.getD 2 0) = 0 ∨ e ps j (z.getD 3 0) = 0

def good (d : ℕ) (c : C) : Prop :=
  (∀ j ∈ List.range d, c.1.getD j 0 ≤ rs1 c.2 j) ∧ sup3 d c.2 ∧ sup4 d c.2 ∧ inj d c.2

def cols (d B : ℕ) : List (List ℕ) := tup (List.range (B+1)) d

def cands (d B : ℕ) : List C :=
  (List.range ((cols d B).length + 1)).flatMap fun k => (tup (cols d B) k).flatMap fun ps =>
    (tup (List.range ((cols d B).length * B + 1)) d).map fun b => (b, ps)

def partOK (d : ℕ) (gs A : List C) : Prop :=
  ∀ x ∈ tup (List.range (bnd d (gs ++ A))) d,
    ((¬ (∃ a ∈ gs, memb (bnd d (gs ++ A)) d a x) ∨ ∃ a ∈ A, memb (bnd d (gs ++ A)) d a x) ∧
     (¬ (∃ a ∈ A, memb (bnd d (gs ++ A)) d a x) ∨ ∃ a ∈ gs, memb (bnd d (gs ++ A)) d a x)) ∧
    ∀ a ∈ A, ∀ b ∈ A, ¬ memb (bnd d (gs ++ A)) d a x ∨ ¬ memb (bnd d (gs ++ A)) d b x ∨ a = b

def testR (d B : ℕ) (gs : List C) : Prop :=
  ∃ n ∈ List.range ((cands d B).length + 1), ∃ A ∈ tup (cands d B) n,
    (∀ c ∈ A, good d c) ∧ partOK d gs A

abbrev W := (ℕ × List (ℕ × List ℕ × List C)) × ℕ

def testP (z : W) : Prop := ∀ R ∈ z.1.2, testR z.1.1 z.2 R.2.2

section prim
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

lemma allL {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun z : α × β => p z.1 z.2) : PrimrecPred fun a => ∀ b ∈ f a, p a b := by
  have hR : PrimrecRel (fun (b : β) (a : α) => p a b) :=
    PrimrecPred.comp hp (Primrec.snd.pair Primrec.fst)
  exact PrimrecRel.comp hR.forall_mem_list hf Primrec.id

lemma exL {f : α → List β} {p : α → β → Prop} (hf : Primrec f)
    (hp : PrimrecPred fun z : α × β => p z.1 z.2) : PrimrecPred fun a => ∃ b ∈ f a, p a b := by
  have hR : PrimrecRel (fun (b : β) (a : α) => p a b) :=
    PrimrecPred.comp hp (Primrec.snd.pair Primrec.fst)
  exact PrimrecRel.comp hR.exists_mem_list hf Primrec.id

lemma ptup {f : α → List β} {n : α → ℕ} (hf : Primrec f) (hn : Primrec n) :
    Primrec fun a => tup (f a) (n a) := by
  have h : Primrec₂ (fun (a : α) (q : ℕ × List (List β)) =>
      q.2.flatMap fun t => (f a).map fun b => b :: t) := by
    refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.list_map (hf.comp (Primrec.fst.comp Primrec.fst)) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  refine (Primrec.nat_rec' hn (Primrec.const [[]]) h).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ m ih => simp only [tup]; rw [← ih]

lemma psum {f : α → List ℕ} (hf : Primrec f) : Primrec fun a => (f a).sum := by
  have h : Primrec₂ (fun (_ : α) (q : ℕ × ℕ) => q.1 + q.2) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const 0) h).of_eq fun a => ?_
  rw [List.sum_eq_foldr]

lemma ppow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a ^ g a := by
  have h : Primrec₂ (fun (a : α) (q : ℕ × ℕ) => q.2 * f a) :=
    Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst)
  refine (Primrec.nat_rec' hg (Primrec.const 1) h).of_eq fun a => ?_
  induction g a with
  | zero => rfl
  | succ m ih => rw [pow_succ, ← ih]

lemma pget {f : α → List ℕ} {j : α → ℕ} (hf : Primrec f) (hj : Primrec j) :
    Primrec fun a => (f a).getD (j a) 0 := (Primrec.list_getD 0).comp hf hj

lemma pget' {f : α → List (List ℕ)} {j : α → ℕ} (hf : Primrec f) (hj : Primrec j) :
    Primrec fun a => (f a).getD (j a) [] := (Primrec.list_getD []).comp hf hj

lemma pe {f : α → List (List ℕ)} {i j : α → ℕ} (hf : Primrec f) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => e (f a) (i a) (j a) := pget (pget' hf hi) hj

lemma prange {f : α → ℕ} (hf : Primrec f) : Primrec fun a => List.range (f a) :=
  Primrec.list_range.comp hf

lemma plen {f : α → List β} (hf : Primrec f) : Primrec fun a => (f a).length :=
  Primrec.list_length.comp hf

lemma prs {f : α → List (List ℕ)} {u : α → List ℕ} {j : α → ℕ}
    (hf : Primrec f) (hu : Primrec u) (hj : Primrec j) :
    Primrec fun a => rs (f a) (u a) (j a) := by
  refine psum (Primrec.list_map (prange (plen hf)) ?_)
  exact Primrec.nat_mul.comp (pget (hu.comp Primrec.fst) Primrec.snd)
    (pe (hf.comp Primrec.fst) Primrec.snd (hj.comp Primrec.fst))

lemma prs1 {f : α → List (List ℕ)} {j : α → ℕ} (hf : Primrec f) (hj : Primrec j) :
    Primrec fun a => rs1 (f a) (j a) :=
  psum (Primrec.list_map (prange (plen hf))
    (pe (hf.comp Primrec.fst) Primrec.snd (hj.comp Primrec.fst)))

lemma pbnd {d : α → ℕ} {l : α → List C} (hd : Primrec d) (hl : Primrec l) :
    Primrec fun a => bnd (d a) (l a) := by
  refine ppow (Primrec.const 2) (ppow (Primrec.const 2) ?_)
  exact Primrec.nat_mul.comp (ppow (Primrec.nat_add.comp (Primrec.encode.comp hl)
    (Primrec.const 1)) hd) (plen hl)

lemma pmemb {N d : α → ℕ} {c : α → C} {x : α → List ℕ} (hN : Primrec N) (hd : Primrec d)
    (hc : Primrec c) (hx : Primrec x) : PrimrecPred fun a => memb (N a) (d a) (c a) (x a) := by
  have h2 := Primrec.snd.comp hc
  have h1 := Primrec.fst.comp hc
  refine exL (ptup (prange hN) (plen h2)) ?_
  refine allL (prange (hd.comp Primrec.fst)) ?_
  have p : Primrec fun z : (α × List ℕ) × ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
  have q : Primrec fun z : (α × List ℕ) × ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  exact PrimrecRel.comp Primrec.eq (pget (hx.comp p) Primrec.snd)
    (Primrec.nat_add.comp (pget (h1.comp p) Primrec.snd) (prs (h2.comp p) q Primrec.snd))

lemma pset {f : α → List (List ℕ)} {i : α → ℕ} (hf : Primrec f) (hi : Primrec i) :
    Primrec fun a => (f a).set (i a) [] :=
  Primrec.list_set.comp hf (hi.pair (Primrec.const []))

lemma ppairL {f : α → List (List ℕ)} {i : α → ℕ} (hf : Primrec f) (hi : Primrec i) :
    Primrec fun a => pairL (f a) (i a) :=
  Primrec.list_cons.comp ((pget' hf hi).pair hf)
    (Primrec.list_cons.comp ((Primrec.const []).pair (pset hf hi)) (Primrec.const []))

lemma pinj {d : α → ℕ} {f : α → List (List ℕ)} (hd : Primrec d) (hf : Primrec f) :
    PrimrecPred fun a => inj (d a) (f a) := by
  refine allL (prange (plen hf)) ?_
  refine allL (ptup (prange (pbnd (hd.comp Primrec.fst) (ppairL (hf.comp Primrec.fst) Primrec.snd)))
    (hd.comp Primrec.fst)) ?_
  have p : Primrec fun z : (α × ℕ) × List ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
  have q : Primrec fun z : (α × ℕ) × List ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  have hN := pbnd (hd.comp p) (ppairL (hf.comp p) q)
  exact PrimrecPred.not (PrimrecPred.and
    (pmemb hN (hd.comp p) ((pget' (hf.comp p) q).pair (hf.comp p)) Primrec.snd)
    (pmemb hN (hd.comp p) ((Primrec.const []).pair (pset (hf.comp p) q)) Primrec.snd))

lemma plt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => ¬ (f a < g a) :=
  PrimrecPred.not (PrimrecRel.comp Primrec.nat_lt hf hg)

lemma pz {f : α → ℕ} (hf : Primrec f) : PrimrecPred fun a => f a = 0 :=
  PrimrecRel.comp Primrec.eq hf (Primrec.const 0)

lemma psup3 {d : α → ℕ} {f : α → List (List ℕ)} (hd : Primrec d) (hf : Primrec f) :
    PrimrecPred fun a => sup3 (d a) (f a) := by
  refine allL (prange (plen hf)) ?_
  refine allL (ptup (prange (hd.comp Primrec.fst)) (Primrec.const 3)) ?_
  have p : Primrec fun z : (α × ℕ) × List ℕ => z.1.1 := Primrec.fst.comp Primrec.fst
  have q : Primrec fun z : (α × ℕ) × List ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  have g : ∀ n : ℕ, Primrec fun z : (α × ℕ) × List ℕ => z.2.getD n 0 :=
    fun n => pget Primrec.snd (Primrec.const n)
  have h : ∀ n : ℕ, PrimrecPred fun z : (α × ℕ) × List ℕ => e (f z.1.1) z.1.2 (z.2.getD n 0) = 0 :=
    fun n => pz (pe (hf.comp p) q (g n))
  exact (plt (g 0) (g 1)).or ((plt (g 1) (g 2)).or ((h 0).or ((h 1).or (h 2))))

lemma psup4 {d : α → ℕ} {f : α → List (List ℕ)} (hd : Primrec d) (hf : Primrec f) :
    PrimrecPred fun a => sup4 (d a) (f a) := by
  refine allL (prange (plen hf)) ?_
  refine allL (prange (plen (hf.comp Primrec.fst))) ?_
  refine allL (ptup (prange (hd.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const 4)) ?_
  have p : Primrec fun z : ((α × ℕ) × ℕ) × List ℕ => z.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have q : Primrec fun z : ((α × ℕ) × ℕ) × List ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have r : Primrec fun z : ((α × ℕ) × ℕ) × List ℕ => z.1.2 := Primrec.snd.comp Primrec.fst
  have g : ∀ n : ℕ, Primrec fun z : ((α × ℕ) × ℕ) × List ℕ => z.2.getD n 0 :=
    fun n => pget Primrec.snd (Primrec.const n)
  have h : ∀ n : ℕ, PrimrecPred fun z : ((α × ℕ) × ℕ) × List ℕ =>
      e (f z.1.1.1) z.1.1.2 (z.2.getD n 0) = 0 := fun n => pz (pe (hf.comp p) q (g n))
  have h' : ∀ n : ℕ, PrimrecPred fun z : ((α × ℕ) × ℕ) × List ℕ =>
      e (f z.1.1.1) z.1.2 (z.2.getD n 0) = 0 := fun n => pz (pe (hf.comp p) r (g n))
  exact (plt (g 0) (g 1)).or ((plt (g 1) (g 2)).or ((plt (g 2) (g 3)).or
    ((h 0).or ((h' 1).or ((h 2).or (h' 3))))))

lemma pgood {d : α → ℕ} {c : α → C} (hd : Primrec d) (hc : Primrec c) :
    PrimrecPred fun a => good (d a) (c a) := by
  have h2 := Primrec.snd.comp hc
  have h1 := Primrec.fst.comp hc
  refine PrimrecPred.and ?_ ((psup3 hd h2).and ((psup4 hd h2).and (pinj hd h2)))
  refine allL (prange hd) ?_
  exact PrimrecRel.comp Primrec.nat_le (pget (h1.comp Primrec.fst) Primrec.snd)
    (prs1 (h2.comp Primrec.fst) Primrec.snd)

lemma pcols {d B : α → ℕ} (hd : Primrec d) (hB : Primrec B) :
    Primrec fun a => cols (d a) (B a) :=
  ptup (prange (Primrec.nat_add.comp hB (Primrec.const 1))) hd

lemma pcands {d B : α → ℕ} (hd : Primrec d) (hB : Primrec B) :
    Primrec fun a => cands (d a) (B a) := by
  have hc := pcols hd hB
  refine Primrec.list_flatMap (prange (Primrec.nat_add.comp (plen hc) (Primrec.const 1))) ?_
  refine Primrec.list_flatMap (ptup (hc.comp Primrec.fst) Primrec.snd) ?_
  have p : Primrec fun z : (α × ℕ) × List (List ℕ) => z.1.1 := Primrec.fst.comp Primrec.fst
  refine Primrec.list_map (ptup (prange (Primrec.nat_add.comp (Primrec.nat_mul.comp
    (plen (hc.comp p)) (hB.comp p)) (Primrec.const 1))) (hd.comp p)) ?_
  exact Primrec.snd.pair (Primrec.snd.comp Primrec.fst)

lemma ppart {d : α → ℕ} {g A : α → List C} (hd : Primrec d) (hg : Primrec g) (hA : Primrec A) :
    PrimrecPred fun a => partOK (d a) (g a) (A a) := by
  have hN := pbnd hd (Primrec.list_append.comp hg hA)
  refine allL (ptup (prange hN) hd) ?_
  have f1 : Primrec fun z : α × List ℕ => z.1 := Primrec.fst
  have ex : ∀ {l : α → List C}, Primrec l → PrimrecPred fun z : α × List ℕ =>
      ∃ a ∈ l z.1, memb (bnd (d z.1) (g z.1 ++ A z.1)) (d z.1) a z.2 := by
    intro l hl
    refine exL (hl.comp f1) ?_
    exact pmemb (hN.comp (f1.comp Primrec.fst)) (hd.comp (f1.comp Primrec.fst)) Primrec.snd
      (Primrec.snd.comp Primrec.fst)
  refine PrimrecPred.and (((ex hg).not.or (ex hA)).and ((ex hA).not.or (ex hg))) ?_
  refine allL (hA.comp f1) ?_
  refine allL (hA.comp (f1.comp Primrec.fst)) ?_
  have p : Primrec fun z : ((α × List ℕ) × C) × C => z.1.1.1 :=
    f1.comp (Primrec.fst.comp Primrec.fst)
  have x : Primrec fun z : ((α × List ℕ) × C) × C => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have q : Primrec fun z : ((α × List ℕ) × C) × C => z.1.2 := Primrec.snd.comp Primrec.fst
  exact (pmemb (hN.comp p) (hd.comp p) q x).not.or
    ((pmemb (hN.comp p) (hd.comp p) Primrec.snd x).not.or (PrimrecRel.comp Primrec.eq q Primrec.snd))

lemma ptestR {d B : α → ℕ} {g : α → List C} (hd : Primrec d) (hB : Primrec B) (hg : Primrec g) :
    PrimrecPred fun a => testR (d a) (B a) (g a) := by
  have hc := pcands hd hB
  refine exL (prange (Primrec.nat_add.comp (plen hc) (Primrec.const 1))) ?_
  refine exL (ptup (hc.comp Primrec.fst) Primrec.snd) ?_
  have p : Primrec fun z : (α × ℕ) × List C => z.1.1 := Primrec.fst.comp Primrec.fst
  refine PrimrecPred.and ?_ (ppart (hd.comp p) (hg.comp p) Primrec.snd)
  exact allL Primrec.snd (pgood ((hd.comp p).comp Primrec.fst) Primrec.snd)

end prim

lemma ptestP : PrimrecPred testP := by
  refine allL (f := fun z : W => z.1.2) (Primrec.snd.comp Primrec.fst) ?_
  exact ptestR (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

lemma mem_tup {α : Type} (l : List α) : ∀ n t, t ∈ tup l n ↔ t.length = n ∧ ∀ a ∈ t, a ∈ l := by
  intro n
  induction n with
  | zero =>
    intro t
    simp only [tup, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | succ n ih =>
    intro t
    simp only [tup, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s, hs, a, ha, rfl⟩
      obtain ⟨h1, h2⟩ := (ih s).mp hs
      refine ⟨by simp [h1], ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact h2 b hb
    · rintro ⟨h1, h2⟩
      cases t with
      | nil => simp at h1
      | cons a s =>
        exact ⟨s, (ih s).mpr ⟨by simpa using h1, fun b hb => h2 b (List.mem_cons_of_mem _ hb)⟩,
          a, h2 a List.mem_cons_self, rfl⟩

lemma lsum (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ t ∈ range n, f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

lemma getD_map_range (f : ℕ → ℕ) (n t : ℕ) (h : t < n) :
    ((List.range n).map f).getD t 0 = f t := by
  simp [List.getD, h]

lemma v_ofFn {d : ℕ} (x : Fin d → ℕ) : v d (List.ofFn x) = x := by
  funext j
  simp [v, List.getD]

lemma ofFn_box {d N : ℕ} (x : Fin d → ℕ) (h : ∀ j, x j < N) :
    List.ofFn x ∈ tup (List.range N) d := by
  rw [mem_tup]
  refine ⟨by simp, ?_⟩
  intro a ha
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp ha
  exact List.mem_range.mpr (h j)

lemma getD_lt {d N : ℕ} {x : List ℕ} (hx : x ∈ tup (List.range N) d) (j : Fin d) :
    x.getD j 0 < N := by
  obtain ⟨h1, h2⟩ := (mem_tup _ _ _).mp hx
  have hj : j.val < x.length := h1 ▸ j.isLt
  rw [List.getD_eq_getElem _ _ hj]
  exact List.mem_range.mp (h2 _ (List.getElem_mem hj))

lemma memb_iff {N d : ℕ} (hN : 0 < N) (c : C) {x : List ℕ} (hx : x ∈ tup (List.range N) d) :
    memb N d c x ↔ v d x ∈ Lin d c := by
  classical
  rw [mem_Lin]
  constructor
  · rintro ⟨u, -, h⟩
    refine ⟨fun t => u.getD t 0, fun j => ?_⟩
    have := h j (List.mem_range.mpr j.isLt)
    rw [rs, lsum] at this
    exact this
  · rintro ⟨u, h⟩
    let w : ℕ → ℕ := fun t => if ∃ j : Fin d, e c.2 t j ≠ 0 then u t else 0
    have hw : ∀ t (j : Fin d), w t * e c.2 t j = u t * e c.2 t j := by
      intro t j
      by_cases h : ∃ j : Fin d, e c.2 t j ≠ 0
      · simp only [w, if_pos h]
      · have : e c.2 t j = 0 := by
          by_contra g; exact h ⟨j, g⟩
        rw [this, mul_zero, mul_zero]
    refine ⟨(List.range c.2.length).map w, (mem_tup _ _ _).mpr ⟨by simp, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
      rw [List.mem_range] at ht ⊢
      by_cases g : ∃ j : Fin d, e c.2 t j ≠ 0
      · simp only [w, if_pos g]
        obtain ⟨j, hj⟩ := g
        have h1 := Finset.single_le_sum (f := fun t => u t * e c.2 t j)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
        have h2 := h j
        have h3 := getD_lt hx j
        have h4 : u t ≤ u t * e c.2 t j := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hj)
        have h5 : v d x j = x.getD j 0 := rfl
        omega
      · simp only [w, if_neg g]; exact hN
    · intro j hj
      rw [rs, lsum]
      have h2 := h ⟨j, List.mem_range.mp hj⟩
      refine h2.trans (congrArg _ (Finset.sum_congr rfl fun t ht => ?_))
      rw [getD_map_range _ _ _ (Finset.mem_range.mp ht)]
      exact (hw t ⟨j, List.mem_range.mp hj⟩).symm

lemma bnd_pos (d : ℕ) (l : List C) : 0 < bnd d l := Nat.pow_pos (by norm_num)

lemma v_box {d N : ℕ} (P : (Fin d → ℕ) → Prop) :
    (∀ x ∈ tup (List.range N) d, P (v d x)) ↔ ∀ x : Fin d → ℕ, (∀ j, x j < N) → P x := by
  constructor
  · intro h x hx
    have := h _ (ofFn_box x hx)
    rwa [v_ofFn] at this
  · intro h x hx
    exact h _ (getD_lt hx)

def Q (gs A : List C) (p : C → Prop) : Prop :=
  ((∃ a ∈ gs, p a) ↔ ∃ a ∈ A, p a) ∧ ∀ a ∈ A, ∀ b ∈ A, p a → p b → a = b

lemma Q_congr (gs A : List C) (p : C → Prop) :
    Q gs A (fun c => c ∈ gs ++ A ∧ p c) ↔ Q gs A p := by
  have h1 : ∀ a ∈ gs, a ∈ gs ++ A := fun a h => List.mem_append_left _ h
  have h2 : ∀ a ∈ A, a ∈ gs ++ A := fun a h => List.mem_append_right _ h
  unfold Q
  constructor
  · rintro ⟨h, g⟩
    refine ⟨⟨?_, ?_⟩, fun a ha b hb pa pb => g a ha b hb ⟨h2 a ha, pa⟩ ⟨h2 b hb, pb⟩⟩
    · rintro ⟨a, ha, pa⟩
      obtain ⟨b, hb, -, pb⟩ := h.mp ⟨a, ha, h1 a ha, pa⟩
      exact ⟨b, hb, pb⟩
    · rintro ⟨a, ha, pa⟩
      obtain ⟨b, hb, -, pb⟩ := h.mpr ⟨a, ha, h2 a ha, pa⟩
      exact ⟨b, hb, pb⟩
  · rintro ⟨h, g⟩
    refine ⟨⟨?_, ?_⟩, fun a ha b hb pa pb => g a ha b hb pa.2 pb.2⟩
    · rintro ⟨a, ha, -, pa⟩
      obtain ⟨b, hb, pb⟩ := h.mp ⟨a, ha, pa⟩
      exact ⟨b, hb, h2 b hb, pb⟩
    · rintro ⟨a, ha, -, pa⟩
      obtain ⟨b, hb, pb⟩ := h.mpr ⟨a, ha, pa⟩
      exact ⟨b, hb, h1 b hb, pb⟩

lemma orIff (p q : Prop) : ((¬p ∨ q) ∧ (¬q ∨ p)) ↔ (p ↔ q) := by tauto

lemma partOK_iff (d : ℕ) (gs A : List C) :
    partOK d gs A ↔ ∀ x : Fin d → ℕ, Q gs A fun c => x ∈ Lin d c := by
  have h1 : partOK d gs A ↔ ∀ x ∈ tup (List.range (bnd d (gs ++ A))) d,
      Q gs A fun c => v d x ∈ Lin d c := by
    refine forall₂_congr fun x hx => ?_
    simp only [memb_iff (bnd_pos _ _) _ hx, Q]
    refine and_congr (orIff _ _) ?_
    refine forall₂_congr fun a _ => forall₂_congr fun b _ => ?_
    tauto
  rw [h1, v_box (fun x => Q gs A fun c => x ∈ Lin d c)]
  constructor
  · intro h
    by_contra g
    push Not at g
    obtain ⟨x, hx⟩ := g
    obtain ⟨y, hy, g⟩ := smallL d (gs ++ A) (fun p => ¬ Q gs A p)
      ⟨x, by rwa [Q_congr]⟩
    rw [Q_congr] at g
    exact g (h y hy)
  · exact fun h x _ => h x

def hom (d : ℕ) (ps : List (List ℕ)) : (Fin ps.length → ℕ) →+ (Fin d → ℕ) where
  toFun u := ∑ i, u i • v d (ps.get i)
  map_zero' := by simp
  map_add' u w := by simp [add_smul, Finset.sum_add_distrib]

lemma hom_apply (d : ℕ) (ps : List (List ℕ)) (u : ℕ → ℕ) (j : Fin d) :
    hom d ps (fun i => u i) j = ∑ t ∈ range ps.length, u t * e ps t j := sumFin d ps u j

lemma hom_single (d : ℕ) (ps : List (List ℕ)) (i : Fin ps.length) :
    hom d ps (Pi.single i 1) = v d (ps.get i) := by
  show ∑ k, (Pi.single i 1 : Fin ps.length → ℕ) k • v d (ps.get k) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma e_set (ps : List (List ℕ)) (i t j : ℕ) (ht : t < ps.length) :
    e (ps.set i []) t j = if t = i then 0 else e ps t j := by
  unfold e
  by_cases h : t = i
  · subst h; simp [List.getD, ht]
  · simp [List.getD, h, Ne.symm h]

lemma upd (n i : ℕ) (hi : i < n) (u : ℕ → ℕ) (a : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ range n, Function.update u i a t * f t + u i * f i =
      ∑ t ∈ range n, u t * f t + a * f i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi),
    ← Finset.add_sum_erase _ (fun t => u t * f t) (Finset.mem_range.mpr hi)]
  have : ∑ t ∈ (range n).erase i, Function.update u i a t * f t =
      ∑ t ∈ (range n).erase i, u t * f t :=
    Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
  rw [this, Function.update_self]
  ring

lemma set_sum (ps : List (List ℕ)) (i j : ℕ) (hi : i < ps.length) (w : ℕ → ℕ) :
    ∑ t ∈ range (ps.set i []).length, w t * e (ps.set i []) t j =
      ∑ t ∈ range ps.length, Function.update w i 0 t * e ps t j := by
  rw [List.length_set]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [e_set _ _ _ _ (Finset.mem_range.mp ht)]
  by_cases h : t = i
  · subst h; simp
  · simp [h]

lemma inj_box (d : ℕ) (ps : List (List ℕ)) : inj d ps ↔ ∀ i < ps.length, ∀ x : Fin d → ℕ,
    ¬ (x ∈ Lin d (ps.getD i [], ps) ∧ x ∈ Lin d ([], ps.set i [])) := by
  unfold inj
  constructor
  · intro h i hi x hx
    have h := h i (List.mem_range.mpr hi)
    obtain ⟨y, hy, g⟩ := smallL d (pairL ps i)
      (fun p => p (ps.getD i [], ps) ∧ p ([], ps.set i []))
      ⟨x, ⟨by simp [pairL], hx.1⟩, ⟨by simp [pairL], hx.2⟩⟩
    have hb := ofFn_box y hy
    apply h _ hb
    rw [memb_iff (bnd_pos _ _) _ hb, memb_iff (bnd_pos _ _) _ hb, v_ofFn]
    exact ⟨g.1.2, g.2.2⟩
  · intro h i hi x hx
    rw [memb_iff (bnd_pos _ _) _ hx, memb_iff (bnd_pos _ _) _ hx]
    exact h i (List.mem_range.mp hi) _

lemma inj_iff (d : ℕ) (ps : List (List ℕ)) : inj d ps ↔ Function.Injective (hom d ps) := by
  rw [inj_box]
  constructor
  · intro h
    have key : ∀ (u w : ℕ → ℕ), hom d ps (fun i => u i) = hom d ps (fun i => w i) →
        ∀ i < ps.length, ¬ w i < u i := by
      intro u w huw i hi hlt
      apply h i hi (fun j => ps.getD i [] |>.getD j 0 |> (· +
        ∑ t ∈ range ps.length, Function.update u i (u i - w i - 1) t * e ps t j))
      refine ⟨mem_Lin.mpr ⟨_, fun j => rfl⟩, mem_Lin.mpr ⟨w, fun j => ?_⟩⟩
      simp only
      rw [set_sum _ _ _ hi]
      have h1 := upd ps.length i hi u (u i - w i - 1) (fun t => e ps t j)
      have h2 := upd ps.length i hi w 0 (fun t => e ps t j)
      have h3 := congrFun huw j
      rw [hom_apply, hom_apply] at h3
      have h4 : (ps.getD i []).getD j 0 = e ps i j := rfl
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
      have h5 : u i - w i - 1 = m := by omega
      rw [h5] at h1 ⊢
      rw [h4]
      have h6 : u i * e ps i j = w i * e ps i j + m * e ps i j + e ps i j := by rw [hm]; ring
      simp only [List.getD_nil] at *
      omega
    intro u w huw
    obtain ⟨u, rfl⟩ := extFin u
    obtain ⟨w, rfl⟩ := extFin w
    funext i
    have h1 := key u w huw i i.isLt
    have h2 := key w u huw.symm i i.isLt
    omega
  · rintro h i hi x ⟨h1, h2⟩
    obtain ⟨u, hu⟩ := mem_Lin.mp h1
    obtain ⟨w, hw⟩ := mem_Lin.mp h2
    have eq : hom d ps (fun k => Function.update u i (u i + 1) k) =
        hom d ps (fun k => Function.update w i 0 k) := by
      funext j
      rw [hom_apply, hom_apply]
      have h1 := hu j
      have h2 := hw j
      simp only at h1 h2
      rw [set_sum _ _ _ hi] at h2
      have h3 := upd ps.length i hi u (u i + 1) (fun t => e ps t j)
      have h4 : (ps.getD i []).getD j 0 = e ps i j := rfl
      have h5 : (u i + 1) * e ps i j = u i * e ps i j + e ps i j := by ring
      simp only [List.getD_nil] at *
      omega
    have := congrFun (h eq) ⟨i, hi⟩
    simp at this

def Good (d k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) : Prop :=
    Function.Injective P ∧
    (∀ i a b c, a < b → b < c → P (Pi.single i 1) a = 0 ∨ P (Pi.single i 1) b = 0 ∨
      P (Pi.single i 1) c = 0) ∧
    (∀ i j a b c e, a < b → b < c → c < e →
      P (Pi.single i 1) a = 0 ∨ P (Pi.single j 1) b = 0 ∨ P (Pi.single i 1) c = 0 ∨
        P (Pi.single j 1) e = 0)

lemma sup3_iff (d : ℕ) (ps : List (List ℕ)) : sup3 d ps ↔
    ∀ (i : Fin ps.length) (a b c : Fin d), a < b → b < c →
      e ps i a = 0 ∨ e ps i b = 0 ∨ e ps i c = 0 := by
  constructor
  · intro h i a b c hab hbc
    have := h i (List.mem_range.mpr i.isLt) [a.val, b.val, c.val]
      ((mem_tup _ _ _).mpr ⟨rfl, by simp⟩)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    have h1 : a.val < b.val := hab
    have h2 : b.val < c.val := hbc
    tauto
  · intro h i hi z hz
    by_cases h1 : z.getD 0 0 < z.getD 1 0
    · by_cases h2 : z.getD 1 0 < z.getD 2 0
      · obtain ⟨hl, hm⟩ := (mem_tup _ _ _).mp hz
        have g : ∀ n < 3, z.getD n 0 < d := by
          intro n hn
          rw [List.getD_eq_getElem _ _ (hl ▸ hn)]
          exact List.mem_range.mp (hm _ (List.getElem_mem _))
        exact Or.inr (Or.inr (h ⟨i, List.mem_range.mp hi⟩ ⟨_, g 0 (by norm_num)⟩
          ⟨_, g 1 (by norm_num)⟩ ⟨_, g 2 (by norm_num)⟩ h1 h2))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1

lemma sup4_iff (d : ℕ) (ps : List (List ℕ)) : sup4 d ps ↔
    ∀ (i j : Fin ps.length) (a b c f : Fin d), a < b → b < c → c < f →
      e ps i a = 0 ∨ e ps j b = 0 ∨ e ps i c = 0 ∨ e ps j f = 0 := by
  constructor
  · intro h i j a b c f hab hbc hcf
    have := h i (List.mem_range.mpr i.isLt) j (List.mem_range.mpr j.isLt)
      [a.val, b.val, c.val, f.val] ((mem_tup _ _ _).mpr ⟨rfl, by simp⟩)
    simp only [List.getD_cons_zero, List.getD_cons_succ] at this
    have h1 : a.val < b.val := hab
    have h2 : b.val < c.val := hbc
    have h3 : c.val < f.val := hcf
    tauto
  · intro h i hi j hj z hz
    by_cases h1 : z.getD 0 0 < z.getD 1 0
    · by_cases h2 : z.getD 1 0 < z.getD 2 0
      · by_cases h3 : z.getD 2 0 < z.getD 3 0
        · obtain ⟨hl, hm⟩ := (mem_tup _ _ _).mp hz
          have g : ∀ n < 4, z.getD n 0 < d := by
            intro n hn
            rw [List.getD_eq_getElem _ _ (hl ▸ hn)]
            exact List.mem_range.mp (hm _ (List.getElem_mem _))
          exact Or.inr (Or.inr (Or.inr (h ⟨i, List.mem_range.mp hi⟩ ⟨j, List.mem_range.mp hj⟩
            ⟨_, g 0 (by norm_num)⟩ ⟨_, g 1 (by norm_num)⟩ ⟨_, g 2 (by norm_num)⟩
            ⟨_, g 3 (by norm_num)⟩ h1 h2 h3)))
        · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1

lemma hom_e (d : ℕ) (ps : List (List ℕ)) (i : Fin ps.length) (j : Fin d) :
    hom d ps (Pi.single i 1) j = e ps i j := by rw [hom_single, e_get]

lemma hom_one (d : ℕ) (ps : List (List ℕ)) (j : Fin d) :
    hom d ps (fun _ => 1) j = rs1 ps j := by
  rw [rs1, lsum]
  have := hom_apply d ps (fun _ => 1) j
  simpa using this

lemma good_iff (d : ℕ) (c : C) : good d c ↔
    v d c.1 ≤ hom d c.2 (fun _ => 1) ∧ Good d _ (hom d c.2) := by
  unfold good Good
  rw [inj_iff, sup3_iff, sup4_iff]
  simp only [hom_e]
  have : (∀ j ∈ List.range d, c.1.getD j 0 ≤ rs1 c.2 j) ↔ v d c.1 ≤ hom d c.2 (fun _ => 1) := by
    constructor
    · intro h j
      rw [hom_one]
      exact h j (List.mem_range.mpr j.isLt)
    · intro h j hj
      have := h ⟨j, List.mem_range.mp hj⟩
      rw [hom_one] at this
      exact this
  rw [this]
  tauto

lemma mem_cands (d B : ℕ) (c : C) : c ∈ cands d B ↔
    c.2.length ≤ (cols d B).length ∧ (∀ p ∈ c.2, p ∈ cols d B) ∧
      c.1 ∈ tup (List.range ((cols d B).length * B + 1)) d := by
  obtain ⟨b, ps⟩ := c
  unfold cands
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, mem_tup (cols d B)]
  constructor
  · rintro ⟨k, hk, qs, ⟨h1, h2⟩, a, ha, h⟩
    cases h
    exact ⟨by omega, h2, ha⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨ps.length, Nat.lt_succ_of_le h1, ps, ⟨rfl, h2⟩, b, h3, rfl⟩

def Piece (d B : ℕ) (U : Set (Fin d → ℕ)) : Prop :=
  ∃ (k : ℕ) (P : (Fin k → ℕ) →+ (Fin d → ℕ)) (b : Fin d → ℕ), Good d k P ∧
        (∀ i j, P (Pi.single i 1) j ≤ B) ∧ b ≤ P (fun _ => 1) ∧
        U = {x | ∃ u, x = b + P u}

lemma fromMap {d k : ℕ} (P : (Fin k → ℕ) →+ (Fin d → ℕ)) :
    ∃ ps : List (List ℕ), ∃ h : k = ps.length, (∀ p ∈ ps, ∃ i, p = List.ofFn (P (Pi.single i 1))) ∧
      ∀ i : Fin k, v d (ps.get (i.cast h)) = P (Pi.single i 1) := by
  refine ⟨List.ofFn fun i => List.ofFn (P (Pi.single i 1)), by simp, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hp
    exact ⟨i, rfl⟩
  · intro i
    simp [v_ofFn]

lemma piece_iff (d B : ℕ) (U : Set (Fin d → ℕ)) :
    Piece d B U ↔ ∃ c ∈ cands d B, good d c ∧ Lin d c = U := by
  constructor
  · rintro ⟨k, P, b, hP, hB, hb, rfl⟩
    obtain ⟨ps, h, h1, h2⟩ := fromMap P
    subst h
    have eP : hom d ps = P := by
      refine AddMonoidHom.ext fun u => ?_
      have : u = ∑ i, u i • (Pi.single i 1 : Fin ps.length → ℕ) := by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [this, map_sum]
      show ∑ i, u i • v d (ps.get i) = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_nsmul, ← h2 i]
      rfl
    have hc : ∀ p ∈ ps, p ∈ cols d B := by
      intro p hp
      obtain ⟨i, rfl⟩ := h1 p hp
      exact ofFn_box _ fun j => Nat.lt_succ_of_le (hB i j)
    have nd : ps.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro i j hij
      have h3 := h2 i
      have h4 := h2 j
      have h5 : P (Pi.single i 1) = P (Pi.single j 1) := by
        rw [← h3, ← h4]
        exact congrArg (v d) hij
      have h6 := congrFun (hP.1 h5) i
      by_contra hne
      simp [hne] at h6
    have hl : ps.length ≤ (cols d B).length := (nd.subperm hc).length_le
    refine ⟨(List.ofFn b, ps), (mem_cands _ _ _).mpr ⟨hl, hc, ofFn_box _ fun j => ?_⟩, ?_, ?_⟩
    · have h3 := hb j
      rw [← eP, hom_one, rs1, lsum] at h3
      refine Nat.lt_succ_of_le (h3.trans ?_)
      refine le_trans (Finset.sum_le_card_nsmul (range ps.length) _ B fun t ht => ?_) ?_
      · have h4 := hB ⟨t, Finset.mem_range.mp ht⟩ j
        rw [← eP, hom_e] at h4
        exact h4
      · rw [card_range, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hl
    · rw [good_iff]
      simp only [v_ofFn, eP]
      exact ⟨hb, hP⟩
    · ext x
      show (∃ u, x = v d (List.ofFn b) + hom d ps u) ↔ _
      rw [v_ofFn, eP]
      rfl
  · rintro ⟨c, hc, hg, rfl⟩
    rw [good_iff] at hg
    obtain ⟨h1, h2, h3⟩ := (mem_cands _ _ _).mp hc
    refine ⟨_, hom d c.2, v d c.1, hg.2, fun i j => ?_, hg.1, rfl⟩
    rw [hom_single]
    exact Nat.le_of_lt_succ (getD_lt (h2 _ (List.get_mem _ _)) j)

lemma testR_iff (d B : ℕ) (gs : List C) : testR d B gs ↔
    ∃ A : Set (Set (Fin d → ℕ)), A.Finite ∧
      (∀ x, x ∈ {x | ∃ a ∈ gs, x ∈ Lin d a} ↔ ∃ U ∈ A, x ∈ U) ∧
      (∀ U ∈ A, ∀ V ∈ A, ∀ x ∈ U, x ∈ V → U = V) ∧ ∀ U ∈ A, Piece d B U := by
  classical
  constructor
  · rintro ⟨n, -, A, hA, hg, hp⟩
    rw [partOK_iff] at hp
    obtain ⟨-, hA⟩ := (mem_tup _ _ _).mp hA
    refine ⟨{U | ∃ c ∈ A, Lin d c = U}, ?_, ?_, ?_, ?_⟩
    · exact (A.toFinset.finite_toSet.image (Lin d)).subset (by
        rintro U ⟨c, hc, rfl⟩
        exact ⟨c, by simpa using hc, rfl⟩)
    · intro x
      refine (hp x).1.trans ?_
      constructor
      · rintro ⟨a, ha, hx⟩; exact ⟨_, ⟨a, ha, rfl⟩, hx⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, hx⟩; exact ⟨a, ha, hx⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ x hx hy
      rw [(hp x).2 a ha b hb hx hy]
    · rintro _ ⟨a, ha, rfl⟩
      exact (piece_iff _ _ _).mpr ⟨a, hA a ha, hg a ha, rfl⟩
  · rintro ⟨A, fA, cov, dis, hP⟩
    have hP' : ∀ U ∈ A, ∃ c, c ∈ cands d B ∧ good d c ∧ Lin d c = U := by
      intro U hU
      obtain ⟨c, h1, h2⟩ := (piece_iff _ _ _).mp (hP U hU)
      exact ⟨c, h1, h2⟩
    choose! r hr1 hr2 hr3 using hP'
    let L : List C := (fA.toFinset.image r).toList
    have hL : ∀ c, c ∈ L ↔ ∃ U ∈ A, r U = c := by
      intro c; simp [L]
    have hsub : ∀ c ∈ L, c ∈ cands d B := by
      intro c hc
      obtain ⟨U, hU, rfl⟩ := (hL c).mp hc
      exact hr1 U hU
    have hlen : L.length ≤ (cands d B).length :=
      ((Finset.nodup_toList _).subperm hsub).length_le
    refine ⟨L.length, List.mem_range.mpr (by omega), L, (mem_tup _ _ _).mpr ⟨rfl, hsub⟩, ?_, ?_⟩
    · intro c hc
      obtain ⟨U, hU, rfl⟩ := (hL c).mp hc
      exact hr2 U hU
    · rw [partOK_iff]
      intro x
      refine ⟨(cov x).trans ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨U, hU, hx⟩
        exact ⟨r U, (hL _).mpr ⟨U, hU, rfl⟩, by show x ∈ Lin d (r U); rw [hr3 U hU]; exact hx⟩
      · rintro ⟨c, hc, hx⟩
        obtain ⟨U, hU, rfl⟩ := (hL c).mp hc
        rw [hr3 U hU] at hx
        exact ⟨U, hU, hx⟩
      · intro a ha b hb hx hy
        obtain ⟨U, hU, rfl⟩ := (hL a).mp ha
        obtain ⟨V, hV, rfl⟩ := (hL b).mp hb
        rw [hr3 U hU] at hx
        rw [hr3 V hV] at hy
        rw [dis U hU V hV x hx hy]

end OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H4

open OMA.P_bounded_cfl_inherent_ambiguity_decidable_R1_H4 in
theorem OMA.solution : OMA.R_bounded_cfl_inherent_ambiguity_decidable_R1.H4 := by
  obtain ⟨inst, h⟩ := ptestP
  refine ⟨fun z => decide (testP z), h.to_comp, ?_⟩
  intro w B
  rw [decide_eq_true_iff]
  exact forall₂_congr fun R _ => testR_iff w.1 B R.2.2

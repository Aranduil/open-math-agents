import OMAStatements.S_mo_286831
open OMA.S_mo_286831

namespace OMA.T

/-- One reversible move between the right pattern `(s, β)` and the left pattern `(α, t)`; stacks are listed top first.
`fwd = true`: `(l, s, β ++ r) ⟶ (α ++ l, t, r)`; `fwd = false`: the opposite direction. -/
structure Move (J I S : Type) where
  s : S
  β : List I
  α : List J
  t : S
  fwd : Bool

/-- left stack, state, right stack -/
abbrev Cfg (J I S : Type) := List J × S × List I

/-- one forward machine step -/
inductive Step {J I S : Type} (ms : List (Move J I S)) : Cfg J I S → Cfg J I S → Prop
  | right (m : Move J I S) (hm : m ∈ ms) (hf : m.fwd = true) (l : List J) (r : List I) :
      Step ms (l, m.s, m.β ++ r) (m.α ++ l, m.t, r)
  | left (m : Move J I S) (hm : m ∈ ms) (hf : m.fwd = false) (l : List J) (r : List I) :
      Step ms (m.α ++ l, m.t, r) (l, m.s, m.β ++ r)

/-- one word is a prefix of the other -/
def Cmp {X : Type} (v w : List X) : Prop := v <+: w ∨ w <+: v

/-- compatibility of an earlier move `m` with a later move `m'`: two moves share a pattern only if the earlier one
enters it and the later one leaves it -/
def Compat {J I S : Type} (m m' : Move J I S) : Prop :=
  (m.t = m'.t → Cmp m.α m'.α → m.fwd = true ∧ m'.fwd = false) ∧
  (m.s = m'.s → Cmp m.β m'.β → m.fwd = false ∧ m'.fwd = true)

/-- a reversible machine -/
def Rev {J I S : Type} (ms : List (Move J I S)) : Prop :=
  ms.Pairwise Compat ∧ (∀ m ∈ ms, ∀ m' ∈ ms, m.fwd ≠ m'.fwd → m.t ≠ m'.s) ∧ ∀ m ∈ ms, m.α ≠ [] ∧ m.β ≠ []

/-- the alphabet of the presentation -/
inductive Lt (J I S : Type) (N : ℕ)
  | a (j : J) | b (i : I) | d (s : S) | lam (k : Fin N) | rho (k : Fin N) | u (k : Fin N) | x | y | s | t

section Words
variable {J I S : Type} (ms : List (Move J I S))

abbrev Word := List (Lt J I S ms.length)

/-- `lam_{k+1} … lam_{N-1}` for the indices satisfying `P` -/
def lams (P : Fin ms.length → Bool) : Word ms := ((List.finRange ms.length).filter P).map Lt.lam
/-- `rho_{N-1} … ` in decreasing order for the indices satisfying `P` -/
def rhos (P : Fin ms.length → Bool) : Word ms := (((List.finRange ms.length).filter P).map Lt.rho).reverse
/-- left stack (top first) written as a word (top last), every letter followed by the full `Lam` -/
def hatA : List J → Word ms
  | [] => []
  | j :: l => hatA l ++ Lt.a j :: lams ms (fun _ => true)
/-- right stack (top first) as a word, every letter preceded by the full `R` -/
def hatB : List I → Word ms
  | [] => []
  | i :: r => rhos ms (fun _ => true) ++ Lt.b i :: hatB r
/-- the word of a configuration -/
def cw (c : Cfg J I S) : Word ms :=
  lams ms (fun _ => true) ++ hatA ms c.1 ++ Lt.d c.2.1 :: hatB ms c.2.2 ++ rhos ms (fun _ => true)
/-- `p_k = Lam_{>k} hatA α d_t R_{>k}` -/
def pw (k : Fin ms.length) : Word ms :=
  lams ms (fun i => k < i) ++ hatA ms (ms.get k).α ++ Lt.d (ms.get k).t :: rhos ms (fun i => k < i)
/-- `p'_k = Lam_{>k} d_s hatB β R_{>k}` -/
def pw' (k : Fin ms.length) : Word ms :=
  lams ms (fun i => k < i) ++ Lt.d (ms.get k).s :: hatB ms (ms.get k).β ++ rhos ms (fun i => k < i)
end Words

/-! Abstract contraction system: `Option K` indexes the rules, `none` is the gadget. -/

/-- the data of a contraction system over an alphabet `X` -/
structure Sys (X K : Type) where
  lam : Option K → X
  rho : Option K → X
  uL : Option K → X
  uR : Option K → X
  p : Option K → List X
  p' : Option K → List X

/-- machine relation `lam p rho ~ lam p' rho` in context, one step -/
inductive MStep {X K : Type} (Q : Sys X K) : List X → List X → Prop
  | mk (k : K) (A B : List X) : MStep Q (A ++ Q.lam (some k) :: Q.p (some k) ++ Q.rho (some k) :: B)
      (A ++ Q.lam (some k) :: Q.p' (some k) ++ Q.rho (some k) :: B)

/-- the machine equivalence `~~` -/
def MEq {X K : Type} (Q : Sys X K) : List X → List X → Prop := Relation.EqvGen (MStep Q)

/-- contraction step -/
inductive DStep {X K : Type} (Q : Sys X K) : List X → List X → Prop
  | l (k : Option K) (A B : List X) :
      DStep Q (A ++ Q.lam k :: Q.p k ++ Q.uL k :: B) (A ++ Q.lam k :: B)
  | r (k : Option K) (A B : List X) :
      DStep Q (A ++ Q.uR k :: Q.p' k ++ Q.rho k :: B) (A ++ Q.rho k :: B)

/-- the congruence of the presented semigroup on words -/
def Sim {X K : Type} (Q : Sys X K) : List X → List X → Prop := Relation.EqvGen (DStep Q)

/-- a typed path word; `src`, `tgt` are the objects (`false` = left side, `true` = right side) -/
def IsPath {X : Type} (src tgt : X → Bool) : Bool → List X → Bool → Prop
  | b, [], b' => b = b'
  | b, c :: w, b' => src c = b ∧ IsPath src tgt (tgt c) w b'

/-- the hypotheses of the Church-Rosser theorem -/
structure Good {X K : Type} (Q : Sys X K) (src tgt : X → Bool) : Prop where
  lam_ty : ∀ k, src (Q.lam k) = false ∧ tgt (Q.lam k) = false
  rho_ty : ∀ k, src (Q.rho k) = true ∧ tgt (Q.rho k) = true
  uL_ty : ∀ k, src (Q.uL k) = true ∧ tgt (Q.uL k) = false
  uR_ty : ∀ k, src (Q.uR k) = true ∧ tgt (Q.uR k) = false
  p_ty : ∀ k, IsPath src tgt false (Q.p k) true
  p'_ty : ∀ k, IsPath src tgt false (Q.p' k) true
  p_free : ∀ k, ∀ c ∈ Q.p k, ¬ (src c = true ∧ tgt c = false)
  p'_free : ∀ k, ∀ c ∈ Q.p' k, ¬ (src c = true ∧ tgt c = false)
  uL_inj : Function.Injective Q.uL
  uR_inj : Function.Injective Q.uR
  u_eq : ∀ k k', Q.uL k = Q.uR k' → k = k' ∧ k ≠ none
  c1 : ∀ k A A', IsPath src tgt false A false → IsPath src tgt false A' false →
    (∀ c ∈ A, ¬ (src c = true ∧ tgt c = false)) → (∀ c ∈ A', ¬ (src c = true ∧ tgt c = false)) →
    MEq Q (A ++ Q.lam k :: Q.p k) (A' ++ Q.lam k :: Q.p k) → A = A'
  c2 : ∀ k B B', IsPath src tgt true B true → IsPath src tgt true B' true →
    (∀ c ∈ B, ¬ (src c = true ∧ tgt c = false)) → (∀ c ∈ B', ¬ (src c = true ∧ tgt c = false)) →
    MEq Q (Q.p' k ++ Q.rho k :: B) (Q.p' k ++ Q.rho k :: B') → B = B'
  c3 : ∀ k k' A B, IsPath src tgt false A false → IsPath src tgt true B true →
    (∀ c ∈ A, ¬ (src c = true ∧ tgt c = false)) → (∀ c ∈ B, ¬ (src c = true ∧ tgt c = false)) →
    ¬ MEq Q (Q.p' k ++ Q.rho k :: B) (A ++ Q.lam k' :: Q.p k')

section Concrete
variable {J I S : Type} (ms : List (Move J I S))

def lsrc {N : ℕ} : Lt J I S N → Bool
  | .a _ => false | .b _ => true | .d _ => false | .lam _ => false | .rho _ => true
  | .u _ => true | .x => false | .y => true | .s => true | .t => true
def ltgt {N : ℕ} : Lt J I S N → Bool
  | .a _ => false | .b _ => true | .d _ => true | .lam _ => false | .rho _ => true
  | .u _ => false | .x => false | .y => true | .s => false | .t => false

/-- the concrete system: `lam_k = lam_k p_k u_k`, `rho_k = u_k p'_k rho_k`, `x = x V y t`, `y = s x U y` -/
def sys (U V : Word ms) : Sys (Lt J I S ms.length) (Fin ms.length) where
  lam := fun k => k.elim .x .lam
  rho := fun k => k.elim .y .rho
  uL := fun k => k.elim .t .u
  uR := fun k => k.elim .s .u
  p := fun k => k.elim (V ++ [.y]) (pw ms)
  p' := fun k => k.elim (.x :: U) (pw' ms)
end Concrete

end OMA.T


namespace OMA.H1

open Relation

/-- The nonempty list underlying an element of the free semigroup. -/
def word {α : Type} (x : FreeSemigroup α) : List α := x.head :: x.tail

theorem word_injective {α : Type} {x y : FreeSemigroup α} (h : word x = word y) : x = y := by
  cases x; cases y
  simp only [word, List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem word_mul {α : Type} (x y : FreeSemigroup α) : word (x * y) = word x ++ word y := rfl

theorem exists_word {α : Type} {l : List α} (h : l ≠ []) : ∃ x : FreeSemigroup α, word x = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨⟨a, t⟩, rfl⟩

/-- One-letter expansion on lists: replace one letter c by a b, for a rule (a, b, c). -/
def LExpand (rules : List Rule) {n : ℕ} (l m : List (Fin n)) : Prop :=
  ∃ (p q : List (Fin n)) (a b c : Fin n), (a.val, b.val, c.val) ∈ rules ∧
    l = p ++ c :: q ∧ m = p ++ a :: b :: q

/-- One-letter expansion on the free semigroup. -/
def Expand (rules : List Rule) {n : ℕ} (x y : FreeSemigroup (Fin n)) : Prop :=
  LExpand rules (word x) (word y)

theorem LExpand.ne_nil {rules : List Rule} {n : ℕ} {l m : List (Fin n)}
    (h : LExpand rules l m) : m ≠ [] := by
  obtain ⟨p, q, a, b, c, _, _, rfl⟩ := h
  simp

theorem rule_unique {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules) {a b a' b' c : Fin n}
    (h : (a.val, b.val, c.val) ∈ rules) (h' : (a'.val, b'.val, c.val) ∈ rules) :
    a = a' ∧ b = b' := by
  have := (hT.2.2 _ h _ h').1 rfl
  exact ⟨Fin.ext this.1, Fin.ext this.2⟩

theorem diamond_aux {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules)
    {p q t q' : List (Fin n)} {a b c a' b' c' : Fin n}
    (h : (a.val, b.val, c.val) ∈ rules) (h' : (a'.val, b'.val, c'.val) ∈ rules)
    (e : c :: q = t ++ c' :: q') :
    p ++ a :: b :: q = (p ++ t) ++ a' :: b' :: q' ∨
      ∃ w, LExpand rules (p ++ a :: b :: q) w ∧ LExpand rules ((p ++ t) ++ a' :: b' :: q') w := by
  cases t with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := rule_unique hT h h'
    left; simp
  | cons d t =>
    simp only [List.cons_append, List.cons.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    right
    refine ⟨p ++ a :: b :: (t ++ a' :: b' :: q'),
      ⟨p ++ a :: b :: t, q', a', b', c', h', by simp, by simp⟩,
      ⟨p, t ++ a' :: b' :: q', a, b, c, h, by simp, rfl⟩⟩

theorem ldiamond {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules) {l m m' : List (Fin n)}
    (h : LExpand rules l m) (h' : LExpand rules l m') :
    m = m' ∨ ∃ w, LExpand rules m w ∧ LExpand rules m' w := by
  obtain ⟨p, q, a, b, c, hr, rfl, rfl⟩ := h
  obtain ⟨p', q', a', b', c', hr', e, rfl⟩ := h'
  rcases List.append_eq_append_iff.1 e with ⟨t, rfl, e'⟩ | ⟨t, rfl, e'⟩
  · exact diamond_aux hT hr hr' e'
  · rcases diamond_aux (p := p') hT hr' hr e' with h | ⟨w, h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨w, h2, h1⟩

theorem diamond {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules)
    {x y z : FreeSemigroup (Fin n)} (h : Expand rules x y) (h' : Expand rules x z) :
    y = z ∨ ∃ w, Expand rules y w ∧ Expand rules z w := by
  rcases ldiamond hT h h' with e | ⟨w, h1, h2⟩
  · exact Or.inl (word_injective e)
  · obtain ⟨w, rfl⟩ := exists_word h1.ne_nil
    exact Or.inr ⟨w, h1, h2⟩

theorem confluent {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules)
    {x y z : FreeSemigroup (Fin n)} (h : ReflTransGen (Expand rules) x y)
    (h' : ReflTransGen (Expand rules) x z) :
    ∃ w, ReflTransGen (Expand rules) y w ∧ ReflTransGen (Expand rules) z w := by
  refine church_rosser (fun a b c hb hc => ?_) h h'
  rcases diamond hT hb hc with rfl | ⟨w, h1, h2⟩
  · exact ⟨b, .refl, .refl⟩
  · exact ⟨w, .single h1, .single h2⟩

theorem Expand.mul_right {rules : List Rule} {n : ℕ} {x y : FreeSemigroup (Fin n)}
    (h : Expand rules x y) (z : FreeSemigroup (Fin n)) : Expand rules (x * z) (y * z) := by
  obtain ⟨p, q, a, b, c, hr, e, e'⟩ := h
  exact ⟨p, q ++ word z, a, b, c, hr, by simp [word_mul, e], by simp [word_mul, e']⟩

theorem Expand.mul_left {rules : List Rule} {n : ℕ} {x y : FreeSemigroup (Fin n)}
    (h : Expand rules x y) (z : FreeSemigroup (Fin n)) : Expand rules (z * x) (z * y) := by
  obtain ⟨p, q, a, b, c, hr, e, e'⟩ := h
  exact ⟨word z ++ p, q, a, b, c, hr, by simp [word_mul, e], by simp [word_mul, e']⟩

theorem expands_mul {rules : List Rule} {n : ℕ} {x y x' y' : FreeSemigroup (Fin n)}
    (h : ReflTransGen (Expand rules) x y) (h' : ReflTransGen (Expand rules) x' y') :
    ReflTransGen (Expand rules) (x * x') (y * y') :=
  (h.lift (fun u => u * x') fun _ _ k => k.mul_right x').trans
    (h'.lift (fun u => y * u) fun _ _ k => k.mul_left y)

theorem expand_of_relation {rules : List Rule} {n : ℕ} {u v : FreeSemigroup (Fin n)}
    (h : relation rules u v) : Expand rules v u := by
  obtain ⟨a, b, c, hr, rfl, rfl⟩ := h
  exact ⟨[], [], a, b, c, hr, rfl, rfl⟩

theorem exists_common_expansion {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules)
    {u v : FreeSemigroup (Fin n)} (h : conGen (relation rules) u v) :
    ∃ w, ReflTransGen (Expand rules) u w ∧ ReflTransGen (Expand rules) v w := by
  have h' : ConGen.Rel (relation rules) u v := h
  clear h
  induction h' with
  | of x y h => exact ⟨x, .refl, .single (expand_of_relation h)⟩
  | refl x => exact ⟨x, .refl, .refl⟩
  | symm _ ih => obtain ⟨w, h1, h2⟩ := ih; exact ⟨w, h2, h1⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨w1, h1, h2⟩ := ih1
    obtain ⟨w2, h3, h4⟩ := ih2
    obtain ⟨w, h5, h6⟩ := confluent hT h2 h3
    exact ⟨w, h1.trans h5, h4.trans h6⟩
  | mul _ _ ih1 ih2 =>
    obtain ⟨w1, h1, h2⟩ := ih1
    obtain ⟨w2, h3, h4⟩ := ih2
    exact ⟨w1 * w2, expands_mul h1 h3, expands_mul h2 h4⟩

theorem conGen_of_expand {rules : List Rule} {n : ℕ} {x y : FreeSemigroup (Fin n)}
    (h : Expand rules x y) : conGen (relation rules) x y := by
  obtain ⟨p, q, a, b, c, hr, e, e'⟩ := h
  have key : conGen (relation rules) (FreeSemigroup.of c)
      (FreeSemigroup.of a * FreeSemigroup.of b) :=
    (conGen (relation rules)).symm (ConGen.Rel.of _ _ ⟨a, b, c, hr, rfl, rfl⟩)
  have key2 : conGen (relation rules) (⟨c, q⟩ : FreeSemigroup (Fin n)) ⟨a, b :: q⟩ := by
    cases q with
    | nil => exact key
    | cons d q => exact (conGen (relation rules)).mul key ((conGen (relation rules)).refl ⟨d, q⟩)
  cases p with
  | nil =>
    have hx : x = ⟨c, q⟩ := word_injective e
    have hy : y = ⟨a, b :: q⟩ := word_injective e'
    rw [hx, hy]; exact key2
  | cons d p =>
    have hx : x = ⟨d, p⟩ * ⟨c, q⟩ := word_injective e
    have hy : y = ⟨d, p⟩ * ⟨a, b :: q⟩ := word_injective e'
    rw [hx, hy]
    exact (conGen (relation rules)).mul ((conGen (relation rules)).refl _) key2

theorem conGen_of_expands {rules : List Rule} {n : ℕ} {x y : FreeSemigroup (Fin n)}
    (h : ReflTransGen (Expand rules) x y) : conGen (relation rules) x y := by
  induction h with
  | refl => exact (conGen (relation rules)).refl _
  | tail _ h ih => exact (conGen (relation rules)).trans ih (conGen_of_expand h)

theorem conGen_iff {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules)
    {u v : FreeSemigroup (Fin n)} : conGen (relation rules) u v ↔
      ∃ w, ReflTransGen (Expand rules) u w ∧ ReflTransGen (Expand rules) v w :=
  ⟨exists_common_expansion hT, fun ⟨_, h1, h2⟩ =>
    (conGen (relation rules)).trans (conGen_of_expands h1)
      ((conGen (relation rules)).symm (conGen_of_expands h2))⟩

theorem hasIdempotent_iff {rules : List Rule} {n : ℕ} (hT : IsTreeLike n rules) :
    HasIdempotent n rules ↔ ∃ u w : FreeSemigroup (Fin n),
      ReflTransGen (Expand rules) (u * u) w ∧ ReflTransGen (Expand rules) u w :=
  exists_congr fun _ => conGen_iff hT

end OMA.H1


namespace OMA.H3

/-! ## (A) Reduction from the halting problem -/

theorem disproof_of_reduction (f : Nat.Partrec.Code → ℕ × List Rule) (hf : Computable f)
    (htree : ∀ c, IsTreeLike (f c).1 (f c).2)
    (hiff : ∀ c, HasIdempotent (f c).1 (f c).2 ↔ (Nat.Partrec.Code.eval c 0).Dom) :
    ¬ (type_of% @OMA.S_mo_286831.main) := by
  rintro ⟨d, hd, h⟩
  refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.2
    ⟨fun c => d (f c), hd.comp hf, funext fun c => propext ?_⟩)
  exact ((h (f c).1 (f c).2 (htree c)).trans (hiff c)).symm

/-! ## (B) A regular element gives an idempotent -/

theorem hasIdempotent_of_regular {n : ℕ} {rules : List Rule} (a t : FreeSemigroup (Fin n))
    (h : conGen (relation rules) (a * t * a) a) : HasIdempotent n rules := by
  refine ⟨a * t, ?_⟩
  have h2 := (conGen (relation rules)).mul h ((conGen (relation rules)).refl t)
  rwa [mul_assoc (a * t) a t] at h2

/-! ## (C) Weight obstruction -/

def weight {n : ℕ} (w : Fin n → ℕ) : FreeSemigroup (Fin n) →ₙ* Multiplicative ℕ :=
  FreeSemigroup.lift fun i => Multiplicative.ofAdd (w i)

theorem weight_pos {n : ℕ} (w : Fin n → ℕ) (hpos : ∀ i, 0 < w i) (u : FreeSemigroup (Fin n)) :
    0 < (weight w u).toAdd := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x => simpa [weight] using hpos x
  | ih2 x y hx hy =>
    rw [map_mul, toAdd_mul]
    exact Nat.add_pos_left hx _

theorem weight_eq_of_conGen {n : ℕ} {rules : List Rule} (w : Fin n → ℕ)
    (hw : ∀ a b c : Fin n, (a.val, b.val, c.val) ∈ rules → w c = w a + w b)
    {u v : FreeSemigroup (Fin n)} (h : conGen (relation rules) u v) :
    weight w u = weight w v := by
  have hle : conGen (relation rules) ≤ Con.ker (weight w) := by
    refine Con.conGen_le.2 ?_
    rintro _ _ ⟨a, b, c, habc, rfl, rfl⟩
    change weight w _ = weight w _
    simp [weight, hw a b c habc, ofAdd_add]
  exact hle h

theorem not_hasIdempotent_of_weight {n : ℕ} {rules : List Rule} (w : Fin n → ℕ)
    (hpos : ∀ i, 0 < w i)
    (hw : ∀ a b c : Fin n, (a.val, b.val, c.val) ∈ rules → w c = w a + w b) :
    ¬ HasIdempotent n rules := by
  rintro ⟨u, hu⟩
  have h := congrArg Multiplicative.toAdd (weight_eq_of_conGen w hw hu)
  have hp := weight_pos w hpos u
  rw [map_mul, toAdd_mul] at h
  omega

/-! ## (D) Building rule lists -/

/-- Mapping any list to rules, with parameters, is primitive recursive. -/
theorem primrec_map_rules {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f g h : α → β → ℕ} (hl : Primrec l)
    (hf : Primrec₂ f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => ((l a).map fun b => (f a b, g a b, h a b) : List Rule) :=
  Primrec.list_map hl (Primrec.pair hf (Primrec.pair hg hh))

/-- Packing a size and two rule lists gives a computable reduction function. -/
theorem computable_pack {α : Type*} [Primcodable α] {N : α → ℕ} {R S : α → List Rule}
    (hN : Primrec N) (hR : Primrec R) (hS : Primrec S) :
    Computable fun a => (N a, R a ++ S a) :=
  (Primrec.pair hN (Primrec.list_append.comp hR hS)).to_comp

def shiftRules (k : ℕ) (rules : List Rule) : List Rule :=
  rules.map fun r => (r.1 + k, r.2.1 + k, r.2.2 + k)

theorem primrec_shiftRules : Primrec₂ shiftRules := by
  have hk : Primrec fun p : (ℕ × List Rule) × Rule => p.1.1 := Primrec.fst.comp Primrec.fst
  have h1 : Primrec fun p : (ℕ × List Rule) × Rule => p.2.1 := Primrec.fst.comp Primrec.snd
  have hs : Primrec fun p : (ℕ × List Rule) × Rule => p.2.2 := Primrec.snd.comp Primrec.snd
  exact primrec_map_rules (l := fun p : ℕ × List Rule => p.2)
    (f := fun p r => r.1 + p.1) (g := fun p r => r.2.1 + p.1) (h := fun p r => r.2.2 + p.1)
    Primrec.snd (Primrec.nat_add.comp h1 hk)
    (Primrec.nat_add.comp (Primrec.fst.comp hs) hk)
    (Primrec.nat_add.comp (Primrec.snd.comp hs) hk)

instance decidableIsTreeLike (n : ℕ) (rules : List Rule) : Decidable (IsTreeLike n rules) := by
  unfold IsTreeLike
  infer_instance

/-- General append: outputs of the new rules are fresh, and no input pair is repeated. -/
theorem isTreeLike_append {n m : ℕ} {R S : List Rule} (hnm : n ≤ m)
    (hR : IsTreeLike n R) (hS : IsTreeLike m S) (hout : ∀ s ∈ S, n ≤ s.2.2)
    (hin : ∀ r ∈ R, ∀ s ∈ S, ¬ (r.1 = s.1 ∧ r.2.1 = s.2.1)) :
    IsTreeLike m (R ++ S) := by
  obtain ⟨hn, hRb, hRi⟩ := hR
  obtain ⟨hm, hSb, hSi⟩ := hS
  refine ⟨hm, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := hRb r hr
      omega
    · exact hSb r hr
  · intro r hr s hs
    rcases List.mem_append.1 hr with hr | hr <;> rcases List.mem_append.1 hs with hs | hs
    · exact hRi r hr s hs
    · have h1 := hRb r hr
      have h2 := hout s hs
      have h3 := hin r hr s hs
      omega
    · have h1 := hRb s hs
      have h2 := hout r hr
      have h3 := hin s hs r hr
      omega
    · exact hSi r hr s hs

/-- Append where each new rule has a fresh output and at least one fresh input. -/
theorem isTreeLike_append_fresh {n m : ℕ} {R S : List Rule} (hnm : n ≤ m)
    (hR : IsTreeLike n R) (hS : IsTreeLike m S) (hout : ∀ s ∈ S, n ≤ s.2.2)
    (hin : ∀ s ∈ S, n ≤ s.1 ∨ n ≤ s.2.1) : IsTreeLike m (R ++ S) := by
  refine isTreeLike_append hnm hR hS hout fun r hr s hs => ?_
  have h1 := hR.2.1 r hr
  have h2 := hin s hs
  omega

theorem isTreeLike_shift {n : ℕ} {R : List Rule} (k : ℕ) (hR : IsTreeLike n R) :
    IsTreeLike (n + k) (shiftRules k R) := by
  obtain ⟨hn, hb, hi⟩ := hR
  refine ⟨by omega, ?_, ?_⟩
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    have := hb r' hr'
    dsimp only
    omega
  · intro r hr s hs
    obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hr
    obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    have := hi r' hr' s' hs'
    dsimp only
    omega

/-- Disjoint union of two tree-like rule lists, the second shifted to fresh letters. -/
theorem isTreeLike_append_shift {n k : ℕ} {R S : List Rule}
    (hR : IsTreeLike n R) (hS : IsTreeLike k S) :
    IsTreeLike (k + n) (R ++ shiftRules n S) := by
  refine isTreeLike_append_fresh (by omega) hR (isTreeLike_shift n hS) ?_ ?_ <;>
  · intro s hs
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hs
    dsimp only
    omega

end OMA.H3

namespace OMA.H7

/-! Gadget forward direction: with x = x V y t and y = s x U y, an equality U = V makes x U y regular. -/

theorem gadget_regular {M : Type*} [Semigroup M] (r : Con M) {x y s t U V : M}
    (hx : r x (x * V * y * t)) (hy : r y (s * x * U * y)) (hUV : r U V) :
    r (x * U * y) (x * U * y * (t * U * s) * (x * U * y)) := by
  have h1 : r (x * U * y) (x * V * y * t * U * y) :=
    r.mul (r.mul hx (r.refl U)) (r.refl y)
  have h2 : r (x * V * y * t * U * y) (x * U * y * t * U * y) :=
    r.mul (r.mul (r.mul (r.mul (r.mul (r.refl x) (r.symm hUV)) (r.refl y)) (r.refl t))
      (r.refl U)) (r.refl y)
  have h3 : r (x * U * y * t * U * y) (x * U * y * t * U * (s * x * U * y)) :=
    r.mul (r.refl _) hy
  have h4 : x * U * y * t * U * (s * x * U * y) = x * U * y * (t * U * s) * (x * U * y) := by
    simp only [mul_assoc]
  rw [h4] at h3
  exact r.trans h1 (r.trans h2 h3)

theorem hasIdempotent_of_gadget {n : ℕ} {rules : List Rule} {x y s t U V : FreeSemigroup (Fin n)}
    (hx : conGen (relation rules) x (x * V * y * t))
    (hy : conGen (relation rules) y (s * x * U * y))
    (hUV : conGen (relation rules) U V) : HasIdempotent n rules :=
  OMA.H3.hasIdempotent_of_regular (x * U * y) (t * U * s)
    ((conGen (relation rules)).symm (gadget_regular _ hx hy hUV))

end OMA.H7


namespace OMA.H9

/-! ## Copied lemmas -/

/-- The nonempty list underlying an element of the free semigroup. -/
def word {α : Type} (x : FreeSemigroup α) : List α := x.head :: x.tail

theorem word_injective {α : Type} {x y : FreeSemigroup α} (h : word x = word y) : x = y := by
  cases x; cases y
  simp only [word, List.cons.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem word_mul {α : Type} (x y : FreeSemigroup α) : word (x * y) = word x ++ word y := rfl

theorem hasIdempotent_of_regular {n : ℕ} {rules : List Rule} (a t : FreeSemigroup (Fin n))
    (h : conGen (relation rules) (a * t * a) a) : HasIdempotent n rules := by
  refine ⟨a * t, ?_⟩
  have h2 := (conGen (relation rules)).mul h ((conGen (relation rules)).refl t)
  rwa [mul_assoc (a * t) a t] at h2

/-- Mapping any list to rules, with parameters, is primitive recursive. -/
theorem primrec_map_rules {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f g h : α → β → ℕ} (hl : Primrec l)
    (hf : Primrec₂ f) (hg : Primrec₂ g) (hh : Primrec₂ h) :
    Primrec fun a => ((l a).map fun b => (f a b, g a b, h a b) : List Rule) :=
  Primrec.list_map hl (Primrec.pair hf (Primrec.pair hg hh))

theorem gadget_regular {M : Type*} [Semigroup M] (r : Con M) {x y s t U V : M}
    (hx : r x (x * V * y * t)) (hy : r y (s * x * U * y)) (hUV : r U V) :
    r (x * U * y) (x * U * y * (t * U * s) * (x * U * y)) := by
  have h1 : r (x * U * y) (x * V * y * t * U * y) :=
    r.mul (r.mul hx (r.refl U)) (r.refl y)
  have h2 : r (x * V * y * t * U * y) (x * U * y * t * U * y) :=
    r.mul (r.mul (r.mul (r.mul (r.mul (r.refl x) (r.symm hUV)) (r.refl y)) (r.refl t))
      (r.refl U)) (r.refl y)
  have h3 : r (x * U * y * t * U * y) (x * U * y * t * U * (s * x * U * y)) :=
    r.mul (r.refl _) hy
  have h4 : x * U * y * t * U * (s * x * U * y) = x * U * y * (t * U * s) * (x * U * y) := by
    simp only [mul_assoc]
  rw [h4] at h3
  exact r.trans h1 (r.trans h2 h3)

theorem hasIdempotent_of_gadget {n : ℕ} {rules : List Rule} {x y s t U V : FreeSemigroup (Fin n)}
    (hx : conGen (relation rules) x (x * V * y * t))
    (hy : conGen (relation rules) y (s * x * U * y))
    (hUV : conGen (relation rules) U V) : HasIdempotent n rules :=
  hasIdempotent_of_regular (x * U * y) (t * U * s)
    ((conGen (relation rules)).symm (gadget_regular _ hx hy hUV))

/-! ## The chain encoding of c = b1 b2 ... bm -/

/-- Rules (b1, k, c), (b2, k+1, k), ..., (b_(m-1), b_m, k+m-3); for m = 2 just (b1, b2, c). -/
def chainRules (c : ℕ) : List ℕ → ℕ → List Rule
  | [], _ => []
  | [_], _ => []
  | [a, b], _ => [(a, b, c)]
  | a :: b :: d :: w, k => (a, k, c) :: chainRules k (b :: d :: w) (k + 1)

theorem chain_conGen_aux {n : ℕ} {rules : List Rule} (l : List (Fin n)) :
    ∀ (a b c : Fin n) (k : ℕ), k + l.length ≤ n →
      chainRules c.val ((a :: b :: l).map Fin.val) k ⊆ rules →
      conGen (relation rules) (FreeSemigroup.of c) ⟨a, b :: l⟩ := by
  induction l with
  | nil =>
    intro a b c k _ h
    refine (conGen (relation rules)).symm (ConGen.Rel.of _ _ ⟨a, b, c, h ?_, rfl, rfl⟩)
    simp [chainRules]
  | cons d l ih =>
    intro a b c k hk h
    simp only [List.length_cons] at hk
    simp only [List.map_cons, chainRules, List.cons_subset] at h
    have h1 : conGen (relation rules) (FreeSemigroup.of c)
        (FreeSemigroup.of a * FreeSemigroup.of (⟨k, by omega⟩ : Fin n)) :=
      (conGen (relation rules)).symm (ConGen.Rel.of _ _ ⟨a, ⟨k, by omega⟩, c, h.1, rfl, rfl⟩)
    have h2 := ih b d ⟨k, by omega⟩ (k + 1) (by omega) (by simpa using h.2)
    exact (conGen (relation rules)).trans h1
      ((conGen (relation rules)).mul ((conGen (relation rules)).refl (FreeSemigroup.of a)) h2)

/-- If the chain rules of c = u are present, then c and u are congruent. -/
theorem chain_conGen {n : ℕ} {rules : List Rule} {c : Fin n} {u : FreeSemigroup (Fin n)} {k : ℕ}
    (h2 : 2 ≤ (word u).length) (hk : k + (word u).length ≤ n + 2)
    (h : chainRules c.val ((word u).map Fin.val) k ⊆ rules) :
    conGen (relation rules) (FreeSemigroup.of c) u := by
  obtain ⟨a, l⟩ := u
  cases l with
  | nil => simp [word] at h2
  | cons b l =>
    simp only [word, List.length_cons] at hk
    exact chain_conGen_aux l a b c k (by omega) h

/-! ## Tree-likeness -/

theorem isTreeLike_mono {n m : ℕ} {R : List Rule} (hnm : n ≤ m) (hR : IsTreeLike n R) :
    IsTreeLike m R := by
  obtain ⟨hn, hb, hi⟩ := hR
  refine ⟨by omega, fun r hr => ?_, hi⟩
  have := hb r hr
  omega

/-- Adding one rule with a new output and a new input pair. -/
theorem isTreeLike_snoc {n a b c : ℕ} {R : List Rule} (hR : IsTreeLike n R)
    (ha : a < n) (hb : b < n) (hc : c < n) (hout : ∀ r ∈ R, r.2.2 ≠ c)
    (hin : ∀ r ∈ R, ¬ (r.1 = a ∧ r.2.1 = b)) : IsTreeLike n (R ++ [(a, b, c)]) := by
  obtain ⟨hn, hRb, hRi⟩ := hR
  refine ⟨hn, ?_, ?_⟩
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact hRb r hr
    · rw [List.mem_singleton.1 hr]
      exact ⟨ha, hb, hc⟩
  · intro r hr s hs
    rcases List.mem_append.1 hr with hr | hr <;> rcases List.mem_append.1 hs with hs | hs
    · exact hRi r hr s hs
    · rw [List.mem_singleton.1 hs]
      exact iff_of_false (hout r hr) (hin r hr)
    · rw [List.mem_singleton.1 hr]
      exact iff_of_false (fun h => hout s hs h.symm) (fun h => hin s hs ⟨h.1.symm, h.2.symm⟩)
    · rw [List.mem_singleton.1 hr, List.mem_singleton.1 hs]
      simp

/-- Appending a chain to a tree-like list whose letters are all below the fresh letters
k, k+1, .... The output c must be new, and the last two letters of w must not be the
input pair of an old rule. -/
theorem isTreeLike_append_chain (w : List ℕ) :
    ∀ (R : List Rule) (c k n : ℕ), IsTreeLike k R → c < k → (∀ b ∈ w, b < k) →
      (∀ r ∈ R, r.2.2 ≠ c) → (∀ r ∈ R, ¬ [r.1, r.2.1] <:+ w) → k ≤ n → k + w.length ≤ n + 2 →
      IsTreeLike n (R ++ chainRules c w k) := by
  induction w with
  | nil =>
    intro R c k n hR _ _ _ _ hkn _
    simpa [chainRules] using isTreeLike_mono hkn hR
  | cons a w ih =>
    intro R c k n hR hc hw hout hin hkn hlen
    match w, ih, hw, hin, hlen with
    | [], _, _, _, _ => simpa [chainRules] using isTreeLike_mono hkn hR
    | [b], _, hw, hin, _ =>
      refine isTreeLike_mono hkn (isTreeLike_snoc hR (hw a (by simp)) (hw b (by simp)) hc hout ?_)
      rintro r hr ⟨rfl, rfl⟩
      exact hin r hr List.suffix_rfl
    | b :: d :: w, ih, hw, hin, hlen =>
      have ha := hw a (by simp)
      have hR' : IsTreeLike (k + 1) (R ++ [(a, k, c)]) := by
        refine isTreeLike_snoc (isTreeLike_mono (by omega) hR) (by omega) (by omega) (by omega)
          hout fun r hr h => ?_
        have := hR.2.1 r hr
        omega
      simp only [List.length_cons] at hlen
      have h := ih (R ++ [(a, k, c)]) k (k + 1) n hR' (by omega)
        (fun e he => (hw e (List.mem_cons_of_mem _ he)).trans (Nat.lt_succ_self k)) ?_ ?_
        (by omega) (by simp only [List.length_cons]; omega)
      · simpa [chainRules] using h
      · intro r hr
        rcases List.mem_append.1 hr with hr | hr
        · exact (hR.2.1 r hr).2.2.ne
        · rw [List.mem_singleton.1 hr]
          exact hc.ne
      · intro r hr hs
        rcases List.mem_append.1 hr with hr | hr
        · exact hin r hr (hs.trans (List.suffix_cons _ _))
        · rw [List.mem_singleton.1 hr] at hs
          exact lt_irrefl k (hw k (List.mem_cons_of_mem _ (hs.subset (by simp))))

/-- A chain on its own is tree-like. -/
theorem isTreeLike_chain {c k n : ℕ} {w : List ℕ} (hc : c < k) (hw : ∀ b ∈ w, b < k)
    (hkn : k ≤ n) (hlen : k + w.length ≤ n + 2) : IsTreeLike n (chainRules c w k) := by
  simpa using isTreeLike_append_chain w [] c k n ⟨by omega, by simp, by simp⟩ hc hw
    (by simp) (by simp) hkn hlen

/-- Shape of chain rules: the output is c or fresh, and the second input is fresh unless the
rule is the last one. -/
theorem mem_chainRules (w : List ℕ) : ∀ (c k : ℕ) (r : Rule), r ∈ chainRules c w k →
    (r.2.2 = c ∨ k ≤ r.2.2) ∧ (k ≤ r.2.1 ∨ [r.1, r.2.1] <:+ w) := by
  induction w with
  | nil => intro c k r h; simp [chainRules] at h
  | cons a w ih =>
    intro c k r h
    match w, ih, h with
    | [], _, h => simp [chainRules] at h
    | [b], _, h =>
      simp only [chainRules, List.mem_singleton] at h
      subst h
      exact ⟨Or.inl rfl, Or.inr List.suffix_rfl⟩
    | b :: d :: w, ih, h =>
      simp only [chainRules, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨Or.inl rfl, Or.inl le_rfl⟩
      · obtain ⟨h1, h2⟩ := ih k (k + 1) r (by simpa [chainRules] using h)
        refine ⟨Or.inr (by omega), ?_⟩
        rcases h2 with h2 | h2
        · exact Or.inl (by omega)
        · exact Or.inr (h2.trans (List.suffix_cons _ _))

theorem suffix_last {a b d : ℕ} {l : List ℕ} (h : [a, b] <:+ l ++ [d]) : b = d := by
  obtain ⟨p, hp⟩ := h
  have := congrArg List.getLast? hp
  simpa using this

/-! ## The gadget -/

/-- The chains of x = x V y t and y = s x U y make an equality U = V give an idempotent. -/
theorem hasIdempotent_of_chains {n : ℕ} {rules : List Rule} {x y s t : Fin n}
    {U V : FreeSemigroup (Fin n)} {k k' : ℕ}
    (hk : k + (word V).length + 1 ≤ n) (hk' : k' + (word U).length + 1 ≤ n)
    (hx : chainRules x.val (x.val :: ((word V).map Fin.val ++ [y.val, t.val])) k ⊆ rules)
    (hy : chainRules y.val (s.val :: x.val :: ((word U).map Fin.val ++ [y.val])) k' ⊆ rules)
    (hUV : conGen (relation rules) U V) : HasIdempotent n rules := by
  have ex : word (FreeSemigroup.of x * V * FreeSemigroup.of y * FreeSemigroup.of t) =
      x :: (word V ++ [y, t]) := by
    simp only [word_mul, List.append_assoc]; rfl
  have ey : word (FreeSemigroup.of s * FreeSemigroup.of x * U * FreeSemigroup.of y) =
      s :: x :: (word U ++ [y]) := by
    simp only [word_mul, List.append_assoc]; rfl
  refine hasIdempotent_of_gadget (x := FreeSemigroup.of x) (y := FreeSemigroup.of y)
    (s := FreeSemigroup.of s) (t := FreeSemigroup.of t) (chain_conGen (k := k) ?_ ?_ ?_)
    (chain_conGen (k := k') ?_ ?_ ?_) hUV
  · rw [ex]; simp
  · rw [ex]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · rw [ex]; simpa using hx
  · rw [ey]; simp
  · rw [ey]; simp only [List.length_cons, List.length_append, List.length_nil]; omega
  · rw [ey]; simpa using hy

/-- The gadget on fresh letters x = n, y = n+1, s = n+2, t = n+3, chain letters from n+4. -/
def gadgetRules (n : ℕ) (U V : List ℕ) : List Rule :=
  chainRules n (n :: (V ++ [n + 1, n + 3])) (n + 4) ++
    chainRules (n + 1) ((n + 2) :: n :: (U ++ [n + 1])) (n + V.length + 5)

theorem isTreeLike_gadget {n : ℕ} {R : List Rule} {U V : List ℕ} (hR : IsTreeLike n R)
    (hU : ∀ b ∈ U, b < n) (hV : ∀ b ∈ V, b < n) :
    IsTreeLike (n + V.length + U.length + 6) (R ++ gadgetRules n U V) := by
  have h1 : IsTreeLike (n + V.length + 5)
      (R ++ chainRules n (n :: (V ++ [n + 1, n + 3])) (n + 4)) := by
    refine isTreeLike_append_chain _ R n (n + 4) _ (isTreeLike_mono (by omega) hR) (by omega)
      ?_ (fun r hr => (hR.2.1 r hr).2.2.ne) ?_ (by omega) (by simp; omega)
    · intro b hb
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
      rcases hb with hb | hb | hb | hb
      · omega
      · have := hV b hb
        omega
      · omega
      · omega
    · intro r hr hs
      have h := hR.2.1 r hr
      have := suffix_last (l := n :: (V ++ [n + 1])) (d := n + 3) (by simpa using hs)
      omega
  rw [gadgetRules, ← List.append_assoc]
  refine isTreeLike_append_chain _ _ (n + 1) _ _ h1 (by omega) ?_ ?_ ?_ (by omega)
    (by simp; omega)
  · intro b hb
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb | hb
    · omega
    · omega
    · have := hU b hb
      omega
    · omega
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · have := hR.2.1 r hr
      omega
    · have := (mem_chainRules _ _ _ _ hr).1
      omega
  · intro r hr hs
    have h := suffix_last (l := (n + 2) :: n :: U) (d := n + 1) (by simpa using hs)
    rcases List.mem_append.1 hr with hr | hr
    · have := hR.2.1 r hr
      omega
    · rcases (mem_chainRules _ _ _ _ hr).2 with h' | h'
      · omega
      · have := suffix_last (l := n :: (V ++ [n + 1])) (d := n + 3) (by simpa using h')
        omega

theorem word_map {α β : Type} (f : α → β) (u : FreeSemigroup α) :
    word (FreeSemigroup.map f u) = (word u).map f := by
  induction u using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x y hx hy => rw [map_mul, word_mul, word_mul, hx, hy, List.map_append]

/-- Congruence is kept when letters and rules are added. -/
theorem conGen_castLE {n m : ℕ} (hnm : n ≤ m) {R S : List Rule} (hRS : R ⊆ S)
    {u v : FreeSemigroup (Fin n)} (h : conGen (relation R) u v) :
    conGen (relation S) (FreeSemigroup.map (Fin.castLE hnm) u)
      (FreeSemigroup.map (Fin.castLE hnm) v) := by
  have h' : ConGen.Rel (relation R) u v := h
  clear h
  induction h' with
  | of x y h =>
    obtain ⟨a, b, c, hr, rfl, rfl⟩ := h
    exact ConGen.Rel.of _ _
      ⟨Fin.castLE hnm a, Fin.castLE hnm b, Fin.castLE hnm c, hRS hr, by simp, by simp⟩
  | refl x => exact (conGen (relation S)).refl _
  | symm _ ih => exact (conGen (relation S)).symm ih
  | trans _ _ ih1 ih2 => exact (conGen (relation S)).trans ih1 ih2
  | mul _ _ ih1 ih2 =>
    rw [map_mul (FreeSemigroup.map (Fin.castLE hnm)), map_mul (FreeSemigroup.map (Fin.castLE hnm))]
    exact (conGen (relation S)).mul ih1 ih2

/-- Forward direction of the reduction: if U = V over R, the extended rules have an idempotent. -/
theorem hasIdempotent_gadget {n : ℕ} {R : List Rule} {U V : FreeSemigroup (Fin n)}
    (hUV : conGen (relation R) U V) :
    HasIdempotent (n + (word V).length + (word U).length + 6)
      (R ++ gadgetRules n ((word U).map Fin.val) ((word V).map Fin.val)) := by
  have hnm : n ≤ n + (word V).length + (word U).length + 6 := by omega
  have e : ∀ W : FreeSemigroup (Fin n),
      (word (FreeSemigroup.map (Fin.castLE hnm) W)).map Fin.val = (word W).map Fin.val := by
    intro W
    rw [word_map, List.map_map]
    rfl
  have l : ∀ W : FreeSemigroup (Fin n),
      (word (FreeSemigroup.map (Fin.castLE hnm) W)).length = (word W).length := by
    intro W
    rw [word_map, List.length_map]
  refine hasIdempotent_of_chains (x := ⟨n, by omega⟩) (y := ⟨n + 1, by omega⟩)
    (s := ⟨n + 2, by omega⟩) (t := ⟨n + 3, by omega⟩) (k := n + 4)
    (k' := n + (word V).length + 5) ?_ ?_ ?_ ?_
    (conGen_castLE hnm (List.subset_append_left _ _) hUV)
  · rw [l]; omega
  · rw [l]; omega
  · rw [e]
    exact fun r hr => List.mem_append_right _ (List.mem_append_left _ hr)
  · rw [e]
    intro r hr
    refine List.mem_append_right _ (List.mem_append_right _ ?_)
    simpa using hr

/-! ## Computability -/

theorem chainRules_eq_map (w : List ℕ) : ∀ c k : ℕ, chainRules c w k =
    (List.range (w.length - 1)).map fun i =>
      (w.getD i 0, if i + 2 = w.length then w.getD (i + 1) 0 else k + i,
        if i = 0 then c else k + i - 1) := by
  induction w with
  | nil => intro c k; simp [chainRules]
  | cons a w ih =>
    intro c k
    match w, ih with
    | [], _ => simp [chainRules]
    | [b], _ => simp [chainRules]
    | b :: d :: w, ih =>
      rw [chainRules, ih k (k + 1)]
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [List.range_succ_eq_map (n := w.length + 1), List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp, List.getD_cons_succ, Nat.succ_eq_add_one]
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · dsimp only
        split_ifs <;> first | rfl | omega
      · dsimp only
        rw [if_neg (Nat.succ_ne_zero i)]
        split_ifs <;> omega

theorem primrec_chainRules :
    Primrec fun p : ℕ × List ℕ × ℕ => chainRules p.1 p.2.1 p.2.2 := by
  have hc : Primrec fun q : (ℕ × List ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hw : Primrec fun q : (ℕ × List ℕ × ℕ) × ℕ => q.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec fun q : (ℕ × List ℕ × ℕ) × ℕ => q.1.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec fun q : (ℕ × List ℕ × ℕ) × ℕ => q.2 := Primrec.snd
  have hki := Primrec.nat_add.comp hk hi
  have hl : Primrec fun p : ℕ × List ℕ × ℕ => List.range (p.2.1.length - 1) :=
    Primrec.list_range.comp (Primrec.nat_sub.comp
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1))
  refine (primrec_map_rules hl
    (f := fun p i => p.2.1.getD i 0)
    (g := fun p i => if i + 2 = p.2.1.length then p.2.1.getD (i + 1) 0 else p.2.2 + i)
    (h := fun p i => if i = 0 then p.1 else p.2.2 + i - 1) ?_ ?_ ?_).of_eq
    fun p => (chainRules_eq_map _ _ _).symm
  · exact (Primrec.list_getD 0).comp hw hi
  · exact Primrec.ite (Primrec.eq.comp (Primrec.nat_add.comp hi (Primrec.const 2))
      (Primrec.list_length.comp hw))
      ((Primrec.list_getD 0).comp hw (Primrec.nat_add.comp hi (Primrec.const 1))) hki
  · exact Primrec.ite (Primrec.eq.comp hi (Primrec.const 0)) hc
      (Primrec.nat_sub.comp hki (Primrec.const 1))

theorem primrec_gadgetRules :
    Primrec fun p : ℕ × List ℕ × List ℕ => gadgetRules p.1 p.2.1 p.2.2 := by
  have hn : Primrec fun p : ℕ × List ℕ × List ℕ => p.1 := Primrec.fst
  have hU : Primrec fun p : ℕ × List ℕ × List ℕ => p.2.1 := Primrec.fst.comp Primrec.snd
  have hV : Primrec fun p : ℕ × List ℕ × List ℕ => p.2.2 := Primrec.snd.comp Primrec.snd
  have ha : ∀ j : ℕ, Primrec fun p : ℕ × List ℕ × List ℕ => p.1 + j :=
    fun j => Primrec.nat_add.comp hn (Primrec.const j)
  have hnil : Primrec fun _ : ℕ × List ℕ × List ℕ => ([] : List ℕ) := Primrec.const []
  have h1 := primrec_chainRules.comp (Primrec.pair hn (Primrec.pair
    (Primrec.list_cons.comp hn (Primrec.list_append.comp hV
      (Primrec.list_cons.comp (ha 1) (Primrec.list_cons.comp (ha 3) hnil)))) (ha 4)))
  have h2 := primrec_chainRules.comp (Primrec.pair (ha 1) (Primrec.pair
    (Primrec.list_cons.comp (ha 2) (Primrec.list_cons.comp hn (Primrec.list_append.comp hU
      (Primrec.list_cons.comp (ha 1) hnil))))
    (Primrec.nat_add.comp (Primrec.nat_add.comp hn (Primrec.list_length.comp hV))
      (Primrec.const 5))))
  exact Primrec.list_append.comp h1 h2

end OMA.H9

namespace OMA.TA
open OMA.T Relation

variable {X K : Type} {Q : Sys X K} {src tgt : X → Bool}

/-- the letters which cut a word into segments -/
def IsU (src tgt : X → Bool) (c : X) : Prop := src c = true ∧ tgt c = false

theorem path_append (A B : List X) (b b' : Bool) :
    IsPath src tgt b (A ++ B) b' ↔ ∃ m, IsPath src tgt b A m ∧ IsPath src tgt m B b' := by
  induction A generalizing b with
  | nil => simp [IsPath]
  | cons c A ih => simp [IsPath, ih, and_assoc]

theorem path_det (A : List X) (b m m' : Bool) (h : IsPath src tgt b A m) (h' : IsPath src tgt b A m') : m = m' := by
  induction A generalizing b with
  | nil => simp only [IsPath] at h h'; rw [← h, ← h']
  | cons c A ih => exact ih _ h.2 h'.2

theorem path_p (hG : Good Q src tgt) (k : Option K) (m : Bool) : IsPath src tgt false (Q.p k) m ↔ m = true := by
  constructor
  · intro h; exact path_det _ _ _ _ h (hG.p_ty k)
  · rintro rfl; exact hG.p_ty k

theorem path_p' (hG : Good Q src tgt) (k : Option K) (m : Bool) : IsPath src tgt false (Q.p' k) m ↔ m = true := by
  constructor
  · intro h; exact path_det _ _ _ _ h (hG.p'_ty k)
  · rintro rfl; exact hG.p'_ty k

theorem free_true (A : List X) (m : Bool) (h : IsPath src tgt true A m) (hf : ∀ c ∈ A, ¬ IsU src tgt c) : m = true := by
  induction A with
  | nil => simpa [IsPath] using h.symm
  | cons c A ih =>
    have h1 : tgt c = true := by
      by_contra hc
      exact hf c (by simp) ⟨h.1, by simpa using hc⟩
    refine ih ?_ (fun d hd => hf d (by simp [hd]))
    have := h.2
    rwa [h1] at this

/-! ### the machine equivalence -/

theorem mrefl (a : List X) : MEq Q a a := EqvGen.refl a
theorem msymm {a b : List X} (h : MEq Q a b) : MEq Q b a := EqvGen.symm _ _ h
theorem mtrans {a b c : List X} (h : MEq Q a b) (h' : MEq Q b c) : MEq Q a c := EqvGen.trans _ _ _ h h'

theorem mctx {a b : List X} (h : MEq Q a b) (A B : List X) : MEq Q (A ++ a ++ B) (A ++ b ++ B) := by
  induction h with
  | rel a b h =>
    obtain ⟨k, A', B'⟩ := h
    have := EqvGen.rel _ _ (MStep.mk (Q := Q) k (A ++ A') (B' ++ B))
    simpa [MEq] using this
  | refl a => exact mrefl _
  | symm a b _ ih => exact msymm ih
  | trans a b c _ _ ih1 ih2 => exact mtrans ih1 ih2

theorem mcat {a b c d : List X} (h : MEq Q a b) (h' : MEq Q c d) : MEq Q (a ++ c) (b ++ d) := by
  have h1 := mctx h [] c
  have h2 := mctx h' b []
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact mtrans h1 h2

theorem mcons (x : X) {a b : List X} (h : MEq Q a b) : MEq Q (x :: a) (x :: b) := mcat (mrefl [x]) h

theorem mpath (hG : Good Q src tgt) {a b : List X} (h : MEq Q a b) (m m' : Bool) :
    IsPath src tgt m a m' ↔ IsPath src tgt m b m' := by
  induction h with
  | rel a b h =>
    obtain ⟨k, A, B⟩ := h
    simp [path_append, IsPath, hG.lam_ty, hG.rho_ty, path_p hG, path_p' hG]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-! ### list splitting -/

theorem split_l {A M X' Y : List X} {v : X} (h : A ++ M = X' ++ v :: Y) (hv : v ∉ M) :
    ∃ Z, A = X' ++ v :: Z ∧ Y = Z ++ M := by
  rcases List.append_eq_append_iff.1 h with ⟨a, _, h2⟩ | ⟨a, h1, h2⟩
  · exact absurd (by simp [h2]) hv
  · cases a with
    | nil => exact absurd (by simp at h2; simp [← h2]) hv
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨a, h1, rfl⟩

theorem split_r {M B X' Y : List X} {v : X} (h : M ++ B = X' ++ v :: Y) (hv : v ∉ M) :
    ∃ Z, B = Z ++ v :: Y ∧ X' = M ++ Z := by
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact ⟨a, h2, h1⟩
  · cases a with
    | nil => exact ⟨[], by simpa using h2.symm, by simpa using h1.symm⟩
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact absurd (by simp [h1]) hv

theorem trich {A B A' B' : List X} {v v' : X} (h : A ++ v :: B = A' ++ v' :: B') :
    (A = A' ∧ v = v' ∧ B = B') ∨ (∃ Z, A' = A ++ v :: Z ∧ B = Z ++ v' :: B') ∨
      (∃ Z, A = A' ++ v' :: Z ∧ B' = Z ++ v :: B) := by
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simpa using h1.symm, h2.1, h2.2⟩
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨a, h1, rfl⟩)
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simpa using h1, h2.1.symm, h2.2.symm⟩
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr (Or.inr ⟨a, h1, rfl⟩)

theorem last_split (P : X → Prop) (l : List X) :
    (∀ c ∈ l, ¬ P c) ∨ ∃ A v B, l = A ++ v :: B ∧ P v ∧ ∀ c ∈ B, ¬ P c := by
  classical
  induction l with
  | nil => left; simp
  | cons c l ih =>
    rcases ih with h | ⟨A, v, B, rfl, hv, hB⟩
    · by_cases hc : P c
      · exact Or.inr ⟨[], c, l, rfl, hc, h⟩
      · left; intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact h d hd
    · exact Or.inr ⟨c :: A, v, B, rfl, hv, hB⟩

theorem first_split (P : X → Prop) (l : List X) :
    (∀ c ∈ l, ¬ P c) ∨ ∃ A v B, l = A ++ v :: B ∧ P v ∧ ∀ c ∈ A, ¬ P c := by
  classical
  induction l with
  | nil => left; simp
  | cons c l ih =>
    by_cases hc : P c
    · exact Or.inr ⟨[], c, l, rfl, hc, by simp⟩
    rcases ih with h | ⟨A, v, B, rfl, hv, hB⟩
    · left; intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact h d hd
    · refine Or.inr ⟨c :: A, v, B, rfl, hv, ?_⟩
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact hB d hd

/-! ### the cutting letters are kept -/

theorem lam_nu (hG : Good Q src tgt) (k : Option K) : ¬ IsU src tgt (Q.lam k) := by simp [IsU, hG.lam_ty]
theorem rho_nu (hG : Good Q src tgt) (k : Option K) : ¬ IsU src tgt (Q.rho k) := by simp [IsU, hG.rho_ty]

theorem lp_nu (hG : Good Q src tgt) (k : Option K) {v : X} (hv : IsU src tgt v) : v ∉ Q.lam k :: Q.p k := by
  intro h
  rcases List.mem_cons.1 h with rfl | h
  · exact lam_nu hG k hv
  · exact hG.p_free k v h hv

theorem pr_nu (hG : Good Q src tgt) (k : Option K) {v : X} (hv : IsU src tgt v) : v ∉ Q.p' k ++ [Q.rho k] := by
  intro h
  rcases List.mem_append.1 h with h | h
  · exact hG.p'_free k v h hv
  · rw [List.mem_singleton] at h; subst h; exact rho_nu hG k hv

theorem win_split {M M' A B X' Y : List X} {v : X} (hM : ∀ A B, MEq Q (A ++ M ++ B) (A ++ M' ++ B)) (hv : v ∉ M)
    (h : A ++ M ++ B = X' ++ v :: Y) :
    ∃ X1 Y1, A ++ M' ++ B = X1 ++ v :: Y1 ∧ MEq Q X' X1 ∧ MEq Q Y Y1 := by
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · refine ⟨A ++ M' ++ a, Y, by simp [h2], ?_, mrefl _⟩
    rw [h1]; exact hM _ _
  · cases a with
    | nil =>
      refine ⟨A ++ M', Y, by simpa using h2.symm, ?_, mrefl _⟩
      have := hM A []
      simp only [List.append_nil] at this h1
      rwa [← h1]
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨Z, rfl, rfl⟩ := split_l h1 hv
      exact ⟨X', Z ++ M' ++ B, by simp, mrefl _, hM _ _⟩

theorem usplit_aux (hG : Good Q src tgt) {v : X} (hv : IsU src tgt v) {W W' : List X} (h : MEq Q W W') :
    (∀ A B, W = A ++ v :: B → ∃ A' B', W' = A' ++ v :: B' ∧ MEq Q A A' ∧ MEq Q B B') ∧
    (∀ A B, W' = A ++ v :: B → ∃ A' B', W = A' ++ v :: B' ∧ MEq Q A A' ∧ MEq Q B B') := by
  induction h with
  | rel a b h =>
    obtain ⟨k, C, D⟩ := h
    have key : ∀ A B, MEq Q (A ++ (Q.lam (some k) :: Q.p (some k) ++ [Q.rho (some k)]) ++ B)
        (A ++ (Q.lam (some k) :: Q.p' (some k) ++ [Q.rho (some k)]) ++ B) := by
      intro A B
      have := EqvGen.rel _ _ (MStep.mk (Q := Q) k A B)
      simpa [MEq] using this
    have n1 : v ∉ Q.lam (some k) :: Q.p (some k) ++ [Q.rho (some k)] := by
      intro h
      rcases List.mem_append.1 h with h | h
      · exact lp_nu hG _ hv h
      · rw [List.mem_singleton] at h; subst h; exact rho_nu hG _ hv
    have n2 : v ∉ Q.lam (some k) :: Q.p' (some k) ++ [Q.rho (some k)] := by
      intro h
      rw [List.cons_append] at h
      rcases List.mem_cons.1 h with h | h
      · subst h; exact lam_nu hG _ hv
      · exact pr_nu hG _ hv h
    constructor
    · intro A B h
      obtain ⟨A', B', h1, h2⟩ := win_split (Q := Q) (A := C) (B := D) key n1 (by simpa using h)
      exact ⟨A', B', by simpa using h1, h2⟩
    · intro A B h
      obtain ⟨A', B', h1, h2⟩ := win_split (Q := Q) (A := C) (B := D) (fun A B => msymm (key A B)) n2 (by simpa using h)
      exact ⟨A', B', by simpa using h1, h2⟩
  | refl a => exact ⟨fun A B h => ⟨A, B, h, mrefl _, mrefl _⟩, fun A B h => ⟨A, B, h, mrefl _, mrefl _⟩⟩
  | symm a b _ ih => exact ⟨ih.2, ih.1⟩
  | trans a b c _ _ ih1 ih2 =>
    constructor
    · intro A B h
      obtain ⟨A', B', h1, h2, h3⟩ := ih1.1 A B h
      obtain ⟨A2, B2, h4, h5, h6⟩ := ih2.1 A' B' h1
      exact ⟨A2, B2, h4, mtrans h2 h5, mtrans h3 h6⟩
    · intro A B h
      obtain ⟨A', B', h1, h2, h3⟩ := ih2.2 A B h
      obtain ⟨A2, B2, h4, h5, h6⟩ := ih1.2 A' B' h1
      exact ⟨A2, B2, h4, mtrans h2 h5, mtrans h3 h6⟩

theorem usplit (hG : Good Q src tgt) {v : X} (hv : IsU src tgt v) {A B W : List X} (h : MEq Q (A ++ v :: B) W) :
    ∃ A' B', W = A' ++ v :: B' ∧ MEq Q A A' ∧ MEq Q B B' := (usplit_aux hG hv h).1 A B rfl

theorem mfree (hG : Good Q src tgt) {a b : List X} (h : MEq Q a b) (ha : ∀ c ∈ a, ¬ IsU src tgt c) :
    ∀ c ∈ b, ¬ IsU src tgt c := by
  intro c hc hu
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hc
  obtain ⟨A', B', rfl, _⟩ := usplit hG hu (msymm h)
  exact ha c (by simp) hu

theorem utrich (hG : Good Q src tgt) {v v' : X} (hv : IsU src tgt v) {A B A' B' : List X}
    (h : MEq Q (A ++ v :: B) (A' ++ v' :: B')) :
    (MEq Q A A' ∧ v = v' ∧ MEq Q B B') ∨ (∃ Z, MEq Q (A ++ v :: Z) A' ∧ MEq Q B (Z ++ v' :: B')) ∨
      (∃ Z, MEq Q (A' ++ v' :: Z) A ∧ MEq Q B' (Z ++ v :: B)) := by
  obtain ⟨A1, B1, h1, h2, h3⟩ := usplit hG hv h
  rcases trich h1 with ⟨rfl, rfl, rfl⟩ | ⟨Z, rfl, rfl⟩ | ⟨Z, rfl, rfl⟩
  · exact Or.inl ⟨h2, rfl, h3⟩
  · exact Or.inr (Or.inr ⟨Z, msymm h2, mcat (mrefl _) (mcons _ (msymm h3))⟩)
  · exact Or.inr (Or.inl ⟨Z, mcat h2 (mrefl _), h3⟩)

/-! ### cancellation -/

theorem cancelL (hG : Good Q src tgt) {k : Option K} {b : Bool} {A A' : List X} (hA : IsPath src tgt b A false)
    (hA' : IsPath src tgt b A' false) (h : MEq Q (A ++ Q.lam k :: Q.p k) (A' ++ Q.lam k :: Q.p k)) : MEq Q A A' := by
  rcases last_split (IsU src tgt) A with hf | ⟨A0, v, A1, rfl, hv, hf⟩
  · have hf' : ∀ c ∈ A' ++ Q.lam k :: Q.p k, ¬ IsU src tgt c := by
      refine mfree hG h ?_
      intro c hc hu
      rcases List.mem_append.1 hc with hc | hc
      · exact hf c hc hu
      · exact lp_nu hG k hu hc
    have hb : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd (free_true A false hA hf) (by simp)
    subst hb
    rw [hG.c1 k A A' hA hA' hf (fun c hc => hf' c (by simp [hc])) h]
    exact mrefl _
  · rw [List.append_assoc, List.cons_append] at h
    obtain ⟨X1, Y1, h1, h2, h3⟩ := usplit hG hv h
    obtain ⟨Z, rfl, rfl⟩ := split_l h1 (lp_nu hG k hv)
    have hf' : ∀ c ∈ Z ++ Q.lam k :: Q.p k, ¬ IsU src tgt c := by
      refine mfree hG h3 ?_
      intro c hc hu
      rcases List.mem_append.1 hc with hc | hc
      · exact hf c hc hu
      · exact lp_nu hG k hu hc
    obtain ⟨m, _, hA⟩ := (path_append _ _ _ _).1 hA
    obtain ⟨m', _, hA'⟩ := (path_append _ _ _ _).1 hA'
    have hA := hA.2
    have hA' := hA'.2
    rw [hv.2] at hA hA'
    rw [hG.c1 k A1 Z hA hA' hf (fun c hc => hf' c (by simp [hc])) h3]
    exact mcat h2 (mrefl _)

theorem cancelR (hG : Good Q src tgt) {k : Option K} {b : Bool} {B B' : List X} (hB : IsPath src tgt true B b)
    (hB' : IsPath src tgt true B' b) (h : MEq Q (Q.p' k ++ Q.rho k :: B) (Q.p' k ++ Q.rho k :: B')) : MEq Q B B' := by
  have e : ∀ C, Q.p' k ++ Q.rho k :: C = (Q.p' k ++ [Q.rho k]) ++ C := by simp
  rcases first_split (IsU src tgt) B with hf | ⟨B0, v, B1, rfl, hv, hf⟩
  · have hf' : ∀ c ∈ Q.p' k ++ Q.rho k :: B', ¬ IsU src tgt c := by
      refine mfree hG h ?_
      intro c hc hu
      rw [e] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact pr_nu hG k hu hc
      · exact hf c hc hu
    have hb : b = true := free_true B b hB hf
    subst hb
    rw [hG.c2 k B B' hB hB' hf (fun c hc => hf' c (by simp [hc])) h]
    exact mrefl _
  · have h' : MEq Q ((Q.p' k ++ Q.rho k :: B0) ++ v :: B1) (Q.p' k ++ Q.rho k :: B') := by simpa using h
    obtain ⟨X1, Y1, h1, h2, h3⟩ := usplit hG hv h'
    rw [e] at h1
    obtain ⟨Z, rfl, rfl⟩ := split_r h1 (pr_nu hG k hv)
    rw [← e] at h2
    have hf' : ∀ c ∈ Q.p' k ++ Q.rho k :: Z, ¬ IsU src tgt c := by
      refine mfree hG h2 ?_
      intro c hc hu
      rw [e] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact pr_nu hG k hu hc
      · exact hf c hc hu
    obtain ⟨m, hB, h5⟩ := (path_append _ _ _ _).1 hB
    obtain ⟨m', hB', h6⟩ := (path_append _ _ _ _).1 hB'
    have h5 := h5.1
    have h6 := h6.1
    rw [hv.1] at h5 h6
    subst h5; subst h6
    rw [hG.c2 k B0 Z hB hB' hf (fun c hc => hf' c (by simp [hc])) h2]
    exact mcat (mrefl _) (mcons _ h3)

/-! ### contraction modulo the machine equivalence -/

inductive RS (Q : Sys X K) : List X → List X → Prop
  | l (k : Option K) (A Y w w' : List X) (h : MEq Q w (A ++ Q.lam k :: (Q.p k ++ Q.uL k :: Y)))
      (h' : MEq Q w' (A ++ Q.lam k :: Y)) : RS Q w w'
  | r (k : Option K) (A B w w' : List X) (h : MEq Q w (A ++ Q.uR k :: (Q.p' k ++ Q.rho k :: B)))
      (h' : MEq Q w' (A ++ Q.rho k :: B)) : RS Q w w'

theorem RS.congr {a b a' b' : List X} (h : RS Q a b) (ha : MEq Q a' a) (hb : MEq Q b' b) : RS Q a' b' := by
  cases h with
  | l k A Y _ _ h h' => exact RS.l k A Y _ _ (mtrans ha h) (mtrans hb h')
  | r k A Y _ _ h h' => exact RS.r k A Y _ _ (mtrans ha h) (mtrans hb h')

theorem dia_ll (hG : Good Q src tgt) {k k' : Option K} {A A' Y Y' Z : List X}
    (h : MEq Q ((A ++ Q.lam k :: Q.p k) ++ Q.uL k :: Z) (A' ++ Q.lam k' :: Q.p k'))
    (hY : MEq Q Y (Z ++ Q.uL k' :: Y')) :
    ∃ w, RS Q (A ++ Q.lam k :: Y) w ∧ RS Q (A' ++ Q.lam k' :: Y') w := by
  obtain ⟨X1, Z1, h1, h2, h3⟩ := usplit hG (hG.uL_ty k) h
  obtain ⟨Z2, rfl, rfl⟩ := split_l h1 (lp_nu hG k' (hG.uL_ty k))
  refine ⟨A ++ Q.lam k :: (Z2 ++ Q.lam k' :: Y'), RS.l k' (A ++ Q.lam k :: Z2) Y' _ _ ?_ ?_,
    RS.l k A (Z2 ++ Q.lam k' :: Y') _ _ ?_ (mrefl _)⟩
  · have := mcat (mrefl A) (mcons (Q.lam k) (mtrans hY (mcat h3 (mrefl (Q.uL k' :: Y')))))
    simpa using this
  · simpa using mrefl (Q := Q) (A ++ Q.lam k :: (Z2 ++ Q.lam k' :: Y'))
  · have := mcat (msymm h2) (mrefl (Q.uL k :: (Z2 ++ Q.lam k' :: Y')))
    simpa using this

theorem dia_rr (hG : Good Q src tgt) {k k' : Option K} {A A' B B' Z : List X}
    (h : MEq Q (A ++ Q.uR k :: Z) A')
    (hY : MEq Q (Q.p' k ++ Q.rho k :: B) (Z ++ Q.uR k' :: (Q.p' k' ++ Q.rho k' :: B'))) :
    ∃ w, RS Q (A ++ Q.rho k :: B) w ∧ RS Q (A' ++ Q.rho k' :: B') w := by
  obtain ⟨Z1, Y1, h1, h2, h3⟩ := usplit hG (hG.uR_ty k') (msymm hY)
  have h1 : (Q.p' k ++ [Q.rho k]) ++ B = Z1 ++ Q.uR k' :: Y1 := by simpa using h1
  obtain ⟨Z2, rfl, rfl⟩ := split_r h1 (pr_nu hG k (hG.uR_ty k'))
  refine ⟨A ++ Q.rho k :: (Z2 ++ Q.rho k' :: B'), RS.r k' (A ++ Q.rho k :: Z2) B' _ _ ?_ ?_,
    RS.r k A (Z2 ++ Q.rho k' :: B') _ _ ?_ (mrefl _)⟩
  · have := mcat (mrefl (A ++ Q.rho k :: Z2)) (mcons (Q.uR k') (msymm h3))
    simpa using this
  · simpa using mrefl (Q := Q) (A ++ Q.rho k :: (Z2 ++ Q.rho k' :: B'))
  · have := mcat (mtrans (msymm h) (mcat (mrefl A) (mcons (Q.uR k) h2))) (mrefl (Q.rho k' :: B'))
    simpa using this

theorem dia_lr {k k' : Option K} {A A' Y B' Z : List X}
    (h : MEq Q ((A ++ Q.lam k :: Q.p k) ++ Q.uL k :: Z) A')
    (hY : MEq Q Y (Z ++ Q.uR k' :: (Q.p' k' ++ Q.rho k' :: B'))) :
    ∃ w, RS Q (A ++ Q.lam k :: Y) w ∧ RS Q (A' ++ Q.rho k' :: B') w := by
  refine ⟨A ++ Q.lam k :: (Z ++ Q.rho k' :: B'), RS.r k' (A ++ Q.lam k :: Z) B' _ _ ?_ ?_,
    RS.l k A (Z ++ Q.rho k' :: B') _ _ ?_ (mrefl _)⟩
  · have := mcat (mrefl A) (mcons (Q.lam k) hY)
    simpa using this
  · simpa using mrefl (Q := Q) (A ++ Q.lam k :: (Z ++ Q.rho k' :: B'))
  · have := mcat (msymm h) (mrefl (Q.rho k' :: B'))
    simpa using this

theorem dia_rl (hG : Good Q src tgt) {k k' : Option K} {b b' : Bool} {A A' B Y' Z : List X}
    (hA' : IsPath src tgt b A' false) (hB : IsPath src tgt true B b')
    (h : MEq Q (A ++ Q.uR k :: Z) (A' ++ Q.lam k' :: Q.p k'))
    (hY : MEq Q (Q.p' k ++ Q.rho k :: B) (Z ++ Q.uL k' :: Y')) :
    ∃ w, RS Q (A ++ Q.rho k :: B) w ∧ RS Q (A' ++ Q.lam k' :: Y') w := by
  have e : ∀ C, Q.p' k ++ Q.rho k :: C = (Q.p' k ++ [Q.rho k]) ++ C := by simp
  obtain ⟨X1, Z1, h1, h2, h3⟩ := usplit hG (hG.uR_ty k) h
  obtain ⟨Z2, rfl, rfl⟩ := split_l h1 (lp_nu hG k' (hG.uR_ty k))
  obtain ⟨Z3, Y3, h4, h5, h6⟩ := usplit hG (hG.uL_ty k') (msymm hY)
  rw [e] at h4
  obtain ⟨B1, rfl, rfl⟩ := split_r h4 (pr_nu hG k (hG.uL_ty k'))
  rw [← e] at h5
  have hc : MEq Q (Q.p' k ++ Q.rho k :: B1) (Z2 ++ Q.lam k' :: Q.p k') := mtrans (msymm h5) h3
  rcases first_split (IsU src tgt) B1 with hf | ⟨B2, v, B3, rfl, hv, hf⟩
  · exfalso
    have hf' : ∀ c ∈ Z2 ++ Q.lam k' :: Q.p k', ¬ IsU src tgt c := by
      refine mfree hG hc ?_
      intro c hc hu
      rw [e] at hc
      rcases List.mem_append.1 hc with hc | hc
      · exact pr_nu hG k hu hc
      · exact hf c hc hu
    obtain ⟨m, _, hA'⟩ := (path_append _ _ _ _).1 hA'
    obtain ⟨m', hB, h7⟩ := (path_append _ _ _ _).1 hB
    have hA' := hA'.2
    have h7 := h7.1
    rw [(hG.uR_ty k).2] at hA'
    rw [(hG.uL_ty k').1] at h7
    subst h7
    exact hG.c3 k k' Z2 B1 hA' hB (fun c hc => hf' c (by simp [hc])) hf hc
  · have hc' : MEq Q ((Q.p' k ++ Q.rho k :: B2) ++ v :: B3) (Z2 ++ Q.lam k' :: Q.p k') := by simpa using hc
    obtain ⟨Q1, W, h8, h9, h10⟩ := usplit hG hv hc'
    obtain ⟨W', rfl, rfl⟩ := split_l h8 (lp_nu hG k' hv)
    refine ⟨A ++ Q.rho k :: (B2 ++ v :: (W' ++ Q.lam k' :: Y')),
      RS.l k' (A ++ Q.rho k :: (B2 ++ v :: W')) Y' _ _ ?_ ?_,
      RS.r k A (B2 ++ v :: (W' ++ Q.lam k' :: Y')) _ _ ?_ (mrefl _)⟩
    · have := mcat (mrefl (A ++ Q.rho k :: (B2 ++ [v]))) (mcat h10 (mcons (Q.uL k') (msymm h6)))
      simpa using this
    · simpa using mrefl (Q := Q) (A ++ Q.rho k :: (B2 ++ v :: (W' ++ Q.lam k' :: Y')))
    · have := mcat (msymm h2) (mcons (Q.uR k) (mcat (msymm h9) (mrefl (v :: (W' ++ Q.lam k' :: Y')))))
      simpa using this

theorem dia_same {j : K} {A A' Y B' : List X}
    (h : MEq Q (A ++ Q.lam (some j) :: Q.p (some j)) A')
    (hY : MEq Q Y (Q.p' (some j) ++ Q.rho (some j) :: B')) :
    MEq Q (A ++ Q.lam (some j) :: Y) (A' ++ Q.rho (some j) :: B') := by
  have h1 := mcat (mrefl A) (mcons (Q.lam (some j)) hY)
  have h2 : MEq Q _ _ := EqvGen.rel _ _ (MStep.mk (Q := Q) j A B')
  have h3 := mcat h (mrefl (Q.rho (some j) :: B'))
  refine mtrans h1 (mtrans ?_ h3)
  have h2 := msymm h2
  simpa using h2

theorem diamond (hG : Good Q src tgt) {b b' : Bool} {w w1 w2 : List X} (hw : IsPath src tgt b w b')
    (h1 : RS Q w w1) (h2 : RS Q w w2) : MEq Q w1 w2 ∨ ∃ w3, RS Q w1 w3 ∧ RS Q w2 w3 := by
  have fin : ∀ {v1 v2 : List X}, MEq Q w1 v1 → MEq Q w2 v2 → (∃ w3, RS Q v1 w3 ∧ RS Q v2 w3) →
      ∃ w3, RS Q w1 w3 ∧ RS Q w2 w3 := by
    rintro v1 v2 e1 e2 ⟨w3, r1, r2⟩
    exact ⟨w3, r1.congr e1 (mrefl _), r2.congr e2 (mrefl _)⟩
  have fin' : ∀ {v1 v2 : List X}, MEq Q w1 v1 → MEq Q w2 v2 → (∃ w3, RS Q v2 w3 ∧ RS Q v1 w3) →
      ∃ w3, RS Q w1 w3 ∧ RS Q w2 w3 := by
    rintro v1 v2 e1 e2 ⟨w3, r1, r2⟩
    exact ⟨w3, r2.congr e1 (mrefl _), r1.congr e2 (mrefl _)⟩
  have tl : ∀ {k : Option K} {A Y : List X}, MEq Q w (A ++ Q.lam k :: (Q.p k ++ Q.uL k :: Y)) →
      IsPath src tgt b A false := by
    intro k A Y h
    have := (mpath hG h b b').1 hw
    simp [path_append, IsPath, hG.lam_ty] at this
    exact this.1
  have tr : ∀ {k : Option K} {A B : List X}, MEq Q w (A ++ Q.uR k :: (Q.p' k ++ Q.rho k :: B)) →
      IsPath src tgt true B b' := by
    intro k A B h
    have := (mpath hG h b b').1 hw
    simp [path_append, IsPath, hG.uR_ty, hG.rho_ty, path_p' hG] at this
    exact this.2
  cases h1 with
  | l k A Y _ _ h1 h1' =>
    cases h2 with
    | l k' A' Y' _ _ h2 h2' =>
      have h : MEq Q ((A ++ Q.lam k :: Q.p k) ++ Q.uL k :: Y) ((A' ++ Q.lam k' :: Q.p k') ++ Q.uL k' :: Y') := by
        simpa using mtrans (msymm h1) h2
      rcases utrich hG (hG.uL_ty k) h with ⟨e1, e2, e3⟩ | ⟨Z, e1, e2⟩ | ⟨Z, e1, e2⟩
      · left
        have := hG.uL_inj e2
        subst this
        have := cancelL hG (tl h1) (tl h2) e1
        exact mtrans h1' (mtrans (mcat this (mcons _ e3)) (msymm h2'))
      · right; exact fin h1' h2' (dia_ll hG e1 e2)
      · right; exact fin' h1' h2' (dia_ll hG e1 e2)
    | r k' A' B' _ _ h2 h2' =>
      have h : MEq Q ((A ++ Q.lam k :: Q.p k) ++ Q.uL k :: Y) (A' ++ Q.uR k' :: (Q.p' k' ++ Q.rho k' :: B')) := by
        simpa using mtrans (msymm h1) h2
      rcases utrich hG (hG.uL_ty k) h with ⟨e1, e2, e3⟩ | ⟨Z, e1, e2⟩ | ⟨Z, e1, e2⟩
      · left
        obtain ⟨rfl, hn⟩ := hG.u_eq _ _ e2
        cases k with
        | none => exact absurd rfl hn
        | some j => exact mtrans h1' (mtrans (dia_same e1 e3) (msymm h2'))
      · right; exact fin h1' h2' (dia_lr e1 e2)
      · right; exact fin' h1' h2' (dia_rl hG (tl h1) (tr h2) e1 e2)
  | r k A B _ _ h1 h1' =>
    cases h2 with
    | l k' A' Y' _ _ h2 h2' =>
      have h : MEq Q (A ++ Q.uR k :: (Q.p' k ++ Q.rho k :: B)) ((A' ++ Q.lam k' :: Q.p k') ++ Q.uL k' :: Y') := by
        simpa using mtrans (msymm h1) h2
      rcases utrich hG (hG.uR_ty k) h with ⟨e1, e2, e3⟩ | ⟨Z, e1, e2⟩ | ⟨Z, e1, e2⟩
      · left
        obtain ⟨rfl, hn⟩ := hG.u_eq _ _ e2.symm
        cases k' with
        | none => exact absurd rfl hn
        | some j => exact mtrans h1' (mtrans (msymm (dia_same (msymm e1) (msymm e3))) (msymm h2'))
      · right; exact fin h1' h2' (dia_rl hG (tl h2) (tr h1) e1 e2)
      · right; exact fin' h1' h2' (dia_lr e1 e2)
    | r k' A' B' _ _ h2 h2' =>
      have h : MEq Q (A ++ Q.uR k :: (Q.p' k ++ Q.rho k :: B)) (A' ++ Q.uR k' :: (Q.p' k' ++ Q.rho k' :: B')) :=
        mtrans (msymm h1) h2
      rcases utrich hG (hG.uR_ty k) h with ⟨e1, e2, e3⟩ | ⟨Z, e1, e2⟩ | ⟨Z, e1, e2⟩
      · left
        have := hG.uR_inj e2
        subst this
        have := cancelR hG (tr h1) (tr h2) e3
        exact mtrans h1' (mtrans (mcat e1 (mcons _ this)) (msymm h2'))
      · right; exact fin h1' h2' (dia_rr hG e1 e2)
      · right; exact fin' h1' h2' (dia_rr hG e1 e2)

/-! ### confluence -/

/-- typed steps modulo the machine equivalence -/
def TS (Q : Sys X K) (src tgt : X → Bool) (b b' : Bool) (w w' : List X) : Prop :=
  IsPath src tgt b w b' ∧ (MEq Q w w' ∨ RS Q w w')

theorem rpath (hG : Good Q src tgt) {w w' : List X} (h : RS Q w w') (b b' : Bool) :
    IsPath src tgt b w b' ↔ IsPath src tgt b w' b' := by
  cases h with
  | l k A Y _ _ h h' =>
    rw [mpath hG h, mpath hG h']
    simp [path_append, IsPath, hG.lam_ty, hG.uL_ty, path_p hG]
  | r k A Y _ _ h h' =>
    rw [mpath hG h, mpath hG h']
    simp [path_append, IsPath, hG.rho_ty, hG.uR_ty, path_p' hG]

theorem ts_confl (hG : Good Q src tgt) (b b' : Bool) (w w1 w2 : List X) (h1 : TS Q src tgt b b' w w1)
    (h2 : TS Q src tgt b b' w w2) :
    ∃ d, ReflGen (TS Q src tgt b b') w1 d ∧ ReflTransGen (TS Q src tgt b b') w2 d := by
  obtain ⟨hw, h1⟩ := h1
  obtain ⟨_, h2⟩ := h2
  have t1 : IsPath src tgt b w1 b' := by
    rcases h1 with h | h
    · exact (mpath hG h _ _).1 hw
    · exact (rpath hG h _ _).1 hw
  have t2 : IsPath src tgt b w2 b' := by
    rcases h2 with h | h
    · exact (mpath hG h _ _).1 hw
    · exact (rpath hG h _ _).1 hw
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact ⟨w2, ReflGen.single ⟨t1, Or.inl (mtrans (msymm h1) h2)⟩, ReflTransGen.refl⟩
    · exact ⟨w2, ReflGen.single ⟨t1, Or.inr (h2.congr (msymm h1) (mrefl _))⟩, ReflTransGen.refl⟩
  · rcases h2 with h2 | h2
    · exact ⟨w1, ReflGen.refl, ReflTransGen.single ⟨t2, Or.inr (h1.congr (msymm h2) (mrefl _))⟩⟩
    · rcases diamond hG hw h1 h2 with h | ⟨w3, h3, h4⟩
      · exact ⟨w2, ReflGen.single ⟨t1, Or.inl h⟩, ReflTransGen.refl⟩
      · exact ⟨w3, ReflGen.single ⟨t1, Or.inr h3⟩, ReflTransGen.single ⟨t2, Or.inr h4⟩⟩

theorem ds_rs {w w' : List X} (h : DStep Q w w') : RS Q w w' := by
  cases h with
  | l k A B => exact RS.l k A B _ _ (by simpa using mrefl (Q := Q) (A ++ Q.lam k :: (Q.p k ++ Q.uL k :: B))) (mrefl _)
  | r k A B => exact RS.r k A B _ _ (by simpa using mrefl (Q := Q) (A ++ Q.uR k :: (Q.p' k ++ Q.rho k :: B))) (mrefl _)

theorem sim_join (hG : Good Q src tgt) (b b' : Bool) {w w' : List X} (h : Sim Q w w') :
    (IsPath src tgt b w b' ↔ IsPath src tgt b w' b') ∧
    (IsPath src tgt b w b' → Join (ReflTransGen (TS Q src tgt b b')) w w') := by
  have E := equivalence_join_reflTransGen (ts_confl hG b b')
  induction h with
  | rel a c h =>
    have h := ds_rs h
    exact ⟨rpath hG h _ _, fun ha => ⟨c, ReflTransGen.single ⟨ha, Or.inr h⟩, ReflTransGen.refl⟩⟩
  | refl a => exact ⟨Iff.rfl, fun _ => E.refl a⟩
  | symm a c _ ih => exact ⟨ih.1.symm, fun h => E.symm (ih.2 (ih.1.2 h))⟩
  | trans a c d _ _ ih1 ih2 => exact ⟨ih1.1.trans ih2.1, fun h => E.trans (ih1.2 h) (ih2.2 (ih1.1.1 h))⟩

/-! ### one-letter words and end letters -/

theorem mone {c : X} {w w' : List X} (h : MEq Q w w') : w = [c] ↔ w' = [c] := by
  induction h with
  | rel a b h =>
    obtain ⟨k, A, B⟩ := h
    constructor <;> intro h <;> exact absurd (congrArg List.length h) (by simp; omega)
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2

theorem rone {c : X} {w w' : List X} (h : RS Q w w') : w ≠ [c] := by
  intro e
  cases h with
  | l k A Y _ _ h h' => exact absurd (congrArg List.length ((mone h).1 e)) (by simp; omega)
  | r k A Y _ _ h h' => exact absurd (congrArg List.length ((mone h).1 e)) (by simp; omega)

theorem ts_one {b b' : Bool} {c : X} {w w' : List X} (h : ReflTransGen (TS Q src tgt b b') w w') (e : w = [c]) :
    w' = [c] := by
  induction h with
  | refl => exact e
  | tail _ h ih =>
    rcases h.2 with h | h
    · exact (mone h).1 ih
    · exact absurd ih (rone h)

/-- both end letters are `c` and there are at least two letters -/
def Ends (c : X) (w : List X) : Prop := w.head? = some c ∧ w.getLast? = some c ∧ 2 ≤ w.length

theorem mends {c : X} {w w' : List X} (h : MEq Q w w') : Ends c w ↔ Ends c w' := by
  induction h with
  | rel a b h =>
    obtain ⟨k, A, B⟩ := h
    have h1 : ∀ M : List X, (A ++ Q.lam (some k) :: M ++ Q.rho (some k) :: B).head? = (A ++ [Q.lam (some k)]).head? := by
      intro M; cases A <;> simp
    have h2 : ∀ M : List X, (A ++ Q.lam (some k) :: M ++ Q.rho (some k) :: B).getLast? =
        (Q.rho (some k) :: B).getLast? := by
      intro M; rw [List.getLast?_append]; simp [List.getLast?_cons]
    unfold Ends
    rw [h1, h1, h2, h2]
    have h3 : ∀ M : List X, 2 ≤ (A ++ Q.lam (some k) :: M ++ Q.rho (some k) :: B).length := by
      intro M; simp; omega
    simp only [h3]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b d _ _ ih1 ih2 => exact ih1.trans ih2

theorem rends (hG : Good Q src tgt) {c : X} (hc : ¬ IsU src tgt c) {w w' : List X} (h : RS Q w w') (hw : Ends c w) :
    Ends c w' := by
  cases h with
  | l k A Y _ _ h h' =>
    rw [mends h] at hw
    rw [mends h']
    obtain ⟨h1, h2, _⟩ := hw
    have e : A ++ Q.lam k :: (Q.p k ++ Q.uL k :: Y) = (A ++ Q.lam k :: Q.p k) ++ Q.uL k :: Y := by simp
    rw [e, List.getLast?_append] at h2
    cases Y with
    | nil =>
      simp at h2
      exact absurd (h2 ▸ hG.uL_ty k) hc
    | cons y Y =>
      refine ⟨?_, ?_, by simp; omega⟩
      · cases A <;> simpa using h1
      · rw [List.getLast?_append]
        simpa [List.getLast?_cons] using h2
  | r k A B _ _ h h' =>
    rw [mends h] at hw
    rw [mends h']
    obtain ⟨h1, h2, _⟩ := hw
    have e : A ++ Q.uR k :: (Q.p' k ++ Q.rho k :: B) = (A ++ Q.uR k :: Q.p' k) ++ Q.rho k :: B := by simp
    rw [e, List.getLast?_append] at h2
    cases A with
    | nil =>
      simp at h1
      exact absurd (h1 ▸ hG.uR_ty k) hc
    | cons y A =>
      refine ⟨by simpa using h1, ?_, by simp; omega⟩
      rw [List.getLast?_append]
      simpa [List.getLast?_cons] using h2

theorem rnu (hG : Good Q src tgt) {c : X} (hc : IsU src tgt c) {w w' : List X} (h : RS Q w w') : w' ≠ [c] := by
  intro e
  cases h with
  | l k A Y _ _ h h' =>
    have := (mone h').1 e
    have h2 : Q.lam k ∈ [c] := by rw [← this]; simp
    rw [List.mem_singleton] at h2
    exact lam_nu hG k (h2 ▸ hc)
  | r k A Y _ _ h h' =>
    have := (mone h').1 e
    have h2 : Q.rho k ∈ [c] := by rw [← this]; simp
    rw [List.mem_singleton] at h2
    exact rho_nu hG k (h2 ▸ hc)

theorem ts_ends (hG : Good Q src tgt) {b b' : Bool} {c : X} {w w' : List X}
    (h : ReflTransGen (TS Q src tgt b b') w w') (hw : Ends c w) : w' ≠ [c] := by
  have ne : ∀ v, Ends c v → v ≠ [c] := by
    rintro v ⟨_, _, h⟩ rfl
    simp at h
  by_cases hc : IsU src tgt c
  · induction h with
    | refl => exact ne _ hw
    | tail _ h ih =>
      rcases h.2 with h | h
      · exact fun e => ih ((mone h).2 e)
      · exact rnu hG hc h
  · refine ne _ ?_
    induction h with
    | refl => exact hw
    | tail _ h ih =>
      rcases h.2 with h | h
      · exact (mends h).1 ih
      · exact rends hG hc h ih

theorem no_regular {X K : Type} {Q : Sys X K} {src tgt : X → Bool} (hG : Good Q src tgt) (c : X) (z : List X) :
    ¬ Sim Q [c] (c :: z ++ [c]) := by
  intro h
  obtain ⟨d, h1, h2⟩ := (sim_join hG (src c) (tgt c) h).2 ⟨rfl, rfl⟩
  have h3 := ts_one h1 rfl
  refine ts_ends hG h2 ⟨by simp, ?_, by simp⟩ h3
  rw [List.getLast?_append]; simp

end OMA.TA

namespace OMA.TL
open OMA.T Relation

/-- replace one letter by its definition -/
inductive EStep {X : Type} (Rl : X → List X → Prop) : List X → List X → Prop
  | mk (c : X) (w A B : List X) (h : Rl c w) : EStep Rl (A ++ c :: B) (A ++ w ++ B)

variable {X : Type} {Rl : X → List X → Prop}

theorem trich {A B A' B' : List X} {v v' : X} (h : A ++ v :: B = A' ++ v' :: B') :
    (A = A' ∧ v = v' ∧ B = B') ∨ (∃ Z, A' = A ++ v :: Z ∧ B = Z ++ v' :: B') ∨
      (∃ Z, A = A' ++ v' :: Z ∧ B' = Z ++ v :: B) := by
  rcases List.append_eq_append_iff.1 h with ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simpa using h1.symm, h2.1, h2.2⟩
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr (Or.inl ⟨a, h1, rfl⟩)
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      exact Or.inl ⟨by simpa using h1, h2.1.symm, h2.2.symm⟩
    | cons c a =>
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact Or.inr (Or.inr ⟨a, h1, rfl⟩)

theorem commute (c c' : X) (w w' A Z B : List X) (h : Rl c w) (h' : Rl c' w') :
    EStep Rl (A ++ w ++ (Z ++ c' :: B)) (A ++ w ++ Z ++ w' ++ B) ∧
    EStep Rl ((A ++ c :: Z) ++ w' ++ B) (A ++ w ++ Z ++ w' ++ B) := by
  constructor
  · have := EStep.mk c' w' (A ++ w ++ Z) B h'
    simpa using this
  · have := EStep.mk c w A (Z ++ w' ++ B) h
    simpa using this

theorem estep_confl (hf : ∀ c w w', Rl c w → Rl c w' → w = w') (a b c : List X) (h : EStep Rl a b) (h' : EStep Rl a c) :
    ∃ d, ReflGen (EStep Rl) b d ∧ ReflTransGen (EStep Rl) c d := by
  generalize ha : a = a' at h'
  obtain ⟨x, w, A, B, h⟩ := h
  obtain ⟨x', w', A', B', h'⟩ := h'
  rcases trich ha with ⟨rfl, rfl, rfl⟩ | ⟨Z, rfl, rfl⟩ | ⟨Z, rfl, rfl⟩
  · rw [hf _ _ _ h h']
    exact ⟨_, ReflGen.refl, ReflTransGen.refl⟩
  · have := commute x x' w w' A Z B' h h'
    exact ⟨_, ReflGen.single this.1, ReflTransGen.single this.2⟩
  · have := commute x' x w' w A' Z B h' h
    exact ⟨_, ReflGen.single this.2, ReflTransGen.single this.1⟩

theorem common (hf : ∀ c w w', Rl c w → Rl c w' → w = w') {a b : List X} (h : EqvGen (EStep Rl) a b) :
    Join (ReflTransGen (EStep Rl)) a b := by
  have E := equivalence_join_reflTransGen (estep_confl hf)
  induction h with
  | rel a c h => exact ⟨c, ReflTransGen.single h, ReflTransGen.refl⟩
  | refl a => exact E.refl a
  | symm a c _ ih => exact E.symm ih
  | trans a c d _ _ ih1 ih2 => exact E.trans ih1 ih2

theorem erefl (a : List X) : EqvGen (EStep Rl) a a := EqvGen.refl a
theorem esymm {a b : List X} (h : EqvGen (EStep Rl) a b) : EqvGen (EStep Rl) b a := EqvGen.symm _ _ h
theorem etrans {a b c : List X} (h : EqvGen (EStep Rl) a b) (h' : EqvGen (EStep Rl) b c) : EqvGen (EStep Rl) a c :=
  EqvGen.trans _ _ _ h h'

theorem eexp {a b : List X} (h : ReflTransGen (EStep Rl) a b) : EqvGen (EStep Rl) a b := by
  induction h with
  | refl => exact erefl _
  | tail _ h ih => exact etrans ih (EqvGen.rel _ _ h)

theorem ectx {a b : List X} (h : EqvGen (EStep Rl) a b) (A B : List X) : EqvGen (EStep Rl) (A ++ a ++ B) (A ++ b ++ B) := by
  induction h with
  | rel a b h =>
    obtain ⟨c, w, A', B', h⟩ := h
    have := EqvGen.rel _ _ (EStep.mk c w (A ++ A') (B' ++ B) h)
    simpa using this
  | refl a => exact erefl _
  | symm a b _ ih => exact esymm ih
  | trans a b c _ _ ih1 ih2 => exact etrans ih1 ih2

theorem ecat {a b c d : List X} (h : EqvGen (EStep Rl) a b) (h' : EqvGen (EStep Rl) c d) :
    EqvGen (EStep Rl) (a ++ c) (b ++ d) := by
  have h1 := ectx h [] c
  have h2 := ectx h' b []
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact etrans h1 h2

theorem exp_append {A B W : List X} (h : ReflTransGen (EStep Rl) (A ++ B) W) :
    ∃ A' B', W = A' ++ B' ∧ ReflTransGen (EStep Rl) A A' ∧ ReflTransGen (EStep Rl) B B' := by
  induction h with
  | refl => exact ⟨A, B, rfl, ReflTransGen.refl, ReflTransGen.refl⟩
  | tail _ h ih =>
    obtain ⟨A', B', e, h1, h2⟩ := ih
    obtain ⟨c, w, P, R, h⟩ := h
    rcases List.append_eq_append_iff.1 e with ⟨a, e1, e2⟩ | ⟨a, e1, e2⟩
    · cases a with
      | nil =>
        simp only [List.nil_append, List.append_nil] at e1 e2
        subst e1; subst e2
        refine ⟨A', w ++ R, by simp, h1, h2.tail ?_⟩
        simpa using EStep.mk c w [] R h
      | cons x a =>
        simp only [List.cons_append, List.cons.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        subst e1
        exact ⟨P ++ w ++ a, B', by simp, h1.tail (EStep.mk c w P a h), h2⟩
    · subst e1; subst e2
      exact ⟨A', a ++ w ++ R, by simp, h1, h2.tail (EStep.mk c w a R h)⟩

theorem exp_nil {W : List X} (h : ReflTransGen (EStep Rl) [] W) : W = [] := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    subst ih
    generalize ha : ([] : List X) = a at h
    obtain ⟨c, w, P, R, h⟩ := h
    simp at ha

theorem exp_replicate (e : List X) (n : ℕ) (W : List X) (h : ReflTransGen (EStep Rl) (List.replicate n e).flatten W) :
    ∃ vs : List (List X), W = vs.flatten ∧ vs.length = n ∧ ∀ v ∈ vs, ReflTransGen (EStep Rl) e v := by
  induction n generalizing W with
  | zero => exact ⟨[], by simpa using exp_nil (by simpa using h), rfl, by simp⟩
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons] at h
    obtain ⟨A', B', rfl, h1, h2⟩ := exp_append h
    obtain ⟨vs, rfl, h3, h4⟩ := ih B' h2
    refine ⟨A' :: vs, by simp, by simp [h3], ?_⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h1
    · exact h4 v hv

theorem inside (x : List X) (hx : x ≠ []) (r : List X) (vs : List (List X)) (hl : x.length ≤ vs.length)
    (h : ReflTransGen (EStep Rl) x (r ++ vs.flatten)) :
    ∃ c X1 X2 p q v vs1 vs2, vs = vs1 ++ v :: vs2 ∧ ReflTransGen (EStep Rl) [c] (p ++ v ++ q) ∧
      X1 ++ p = r ++ vs1.flatten ∧ q ++ X2 = vs2.flatten := by
  induction x generalizing r vs with
  | nil => exact absurd rfl hx
  | cons c x ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      have h' : ReflTransGen (EStep Rl) ([c] ++ x) (r ++ (v :: vs).flatten) := h
      obtain ⟨wc, W', e, h1, h2⟩ := exp_append h'
      rw [List.flatten_cons, ← List.append_assoc] at e
      have base : ∀ q, wc = (r ++ v) ++ q → vs.flatten = q ++ W' → ∃ c X1 X2 p q v' vs1 vs2,
          v :: vs = vs1 ++ v' :: vs2 ∧ ReflTransGen (EStep Rl) [c] (p ++ v' ++ q) ∧
          X1 ++ p = r ++ vs1.flatten ∧ q ++ X2 = vs2.flatten := by
        intro q e1 e2
        exact ⟨c, [], W', r, q, v, [], vs, rfl, e1 ▸ h1, by simp, e2.symm⟩
      rcases List.append_eq_append_iff.1 e with ⟨q, e1, e2⟩ | ⟨r', e1, e2⟩
      · exact base q e1 e2
      · by_cases hx' : x = []
        · subst hx'
          have hW := exp_nil h2
          subst hW
          have h3 := List.append_eq_nil_iff.1 e2.symm
          refine base [] ?_ (by simp [h3.2])
          rw [e1, h3.1]; simp
        · subst e2
          obtain ⟨c', X1, X2, p, q, v', vs1, vs2, e3, h4, e5, e6⟩ := ih hx' r' vs (by simpa using hl) h2
          refine ⟨c', wc ++ X1, X2, p, q, v', v :: vs1, vs2, by simp [e3], h4, ?_, e6⟩
          rw [List.append_assoc, e5, List.flatten_cons, ← List.append_assoc, ← List.append_assoc, e1]

theorem absorb {e : List X} (h : EqvGen (EStep Rl) (e ++ e) e) (vs : List (List X))
    (hv : ∀ v ∈ vs, EqvGen (EStep Rl) e v) : EqvGen (EStep Rl) (e ++ vs.flatten) e := by
  induction vs with
  | nil => simpa using erefl e
  | cons v vs ih =>
    have h1 := ecat (ecat (erefl (Rl := Rl) e) (esymm (hv v (by simp)))) (erefl vs.flatten)
    have h2 := ecat h (erefl vs.flatten)
    have h3 := ih (fun v hv' => hv v (by simp [hv']))
    rw [List.flatten_cons, ← List.append_assoc]
    exact etrans h1 (etrans h2 h3)

theorem claimL {X : Type} {Rl : X → List X → Prop} (hf : ∀ c w w', Rl c w → Rl c w' → w = w') (hne : ∀ c w, Rl c w → w ≠ [])
    {e : List X} (he : e ≠ []) (h : Relation.EqvGen (EStep Rl) (e ++ e) e) :
    ∃ c z, Relation.EqvGen (EStep Rl) [c] (c :: z ++ [c]) := by
  obtain ⟨n, hn⟩ : ∃ n, e.length = n + 1 := ⟨e.length - 1, by have := List.length_pos_of_ne_nil he; omega⟩
  have h1 : EqvGen (EStep Rl) e (List.replicate (n + 1) e).flatten := by
    rw [List.replicate_succ, List.flatten_cons]
    exact esymm (absorb h _ (fun v hv => by rw [List.eq_of_mem_replicate hv]; exact erefl _))
  obtain ⟨W, h2, h3⟩ := common hf h1
  obtain ⟨vs, rfl, hl, hv⟩ := exp_replicate e _ _ h3
  obtain ⟨c, X1, X2, p, q, v, vs1, vs2, rfl, h4, e1, e2⟩ := inside e he [] vs (by omega) (by simpa using h2)
  rw [List.nil_append] at e1
  have a1 : EqvGen (EStep Rl) (e ++ (X1 ++ p)) e := by
    rw [e1]; exact absorb h _ (fun v hv' => eexp (hv v (by simp [hv'])))
  have a2 : EqvGen (EStep Rl) (e ++ (q ++ X2)) e := by
    rw [e2]; exact absorb h _ (fun v hv' => eexp (hv v (by simp [hv'])))
  have a3 : EqvGen (EStep Rl) [c] (p ++ e ++ q) :=
    etrans (eexp h4) (esymm (ecat (ecat (erefl p) (eexp (hv v (by simp)))) (erefl q)))
  refine ⟨c, X2 ++ e ++ X1, ?_⟩
  have b1 : EqvGen (EStep Rl) ([c] ++ (X2 ++ e ++ X1) ++ [c]) ((p ++ e ++ q) ++ (X2 ++ e ++ X1) ++ (p ++ e ++ q)) :=
    ecat (ecat a3 (erefl _)) a3
  have b2 : EqvGen (EStep Rl) (p ++ ((e ++ (q ++ X2)) ++ (e ++ (X1 ++ p))) ++ (e ++ q)) (p ++ (e ++ e) ++ (e ++ q)) :=
    ecat (ecat (erefl p) (ecat a2 a1)) (erefl _)
  have b3 : EqvGen (EStep Rl) (p ++ (e ++ e) ++ (e ++ q)) (p ++ e ++ (e ++ q)) :=
    ecat (ecat (erefl p) h) (erefl _)
  have b4 : EqvGen (EStep Rl) (p ++ (e ++ e) ++ q) (p ++ e ++ q) := ecat (ecat (erefl p) h) (erefl _)
  have b5 : EqvGen (EStep Rl) (p ++ ((e ++ (q ++ X2)) ++ (e ++ (X1 ++ p))) ++ (e ++ q)) (p ++ e ++ q) :=
    etrans b2 (etrans b3 (by simpa using b4))
  have b6 : EqvGen (EStep Rl) ([c] ++ (X2 ++ e ++ X1) ++ [c]) (p ++ e ++ q) :=
    etrans b1 (by simpa using b5)
  exact etrans a3 (esymm b6)

theorem sim_iff_estep {X K : Type} (Q : Sys X K) (a b : List X) :
    Relation.EqvGen (EStep (fun (c : X) (w : List X) => (∃ k, c = Q.lam k ∧ w = Q.lam k :: Q.p k ++ [Q.uL k]) ∨
      (∃ k, c = Q.rho k ∧ w = Q.uR k :: Q.p' k ++ [Q.rho k]))) a b ↔ Sim Q a b := by
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨c, w, A, B, h⟩ := h
      rcases h with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
      · have : Sim Q _ _ := EqvGen.symm _ _ (EqvGen.rel _ _ (DStep.l (Q := Q) k A B))
        simpa using this
      · have : Sim Q _ _ := EqvGen.symm _ _ (EqvGen.rel _ _ (DStep.r (Q := Q) k A B))
        simpa using this
    | refl a => exact EqvGen.refl a
    | symm a b _ ih => exact EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel a b h =>
      cases h with
      | l k A B =>
        refine esymm ?_
        have := EqvGen.rel _ _ (EStep.mk (Rl := fun (c : X) (w : List X) =>
          (∃ k, c = Q.lam k ∧ w = Q.lam k :: Q.p k ++ [Q.uL k]) ∨
          (∃ k, c = Q.rho k ∧ w = Q.uR k :: Q.p' k ++ [Q.rho k])) (Q.lam k) _ A B (Or.inl ⟨k, rfl, rfl⟩))
        simpa using this
      | r k A B =>
        refine esymm ?_
        have := EqvGen.rel _ _ (EStep.mk (Rl := fun (c : X) (w : List X) =>
          (∃ k, c = Q.lam k ∧ w = Q.lam k :: Q.p k ++ [Q.uL k]) ∨
          (∃ k, c = Q.rho k ∧ w = Q.uR k :: Q.p' k ++ [Q.rho k])) (Q.rho k) _ A B (Or.inr ⟨k, rfl, rfl⟩))
        simpa using this
    | refl a => exact EqvGen.refl a
    | symm a b _ ih => exact EqvGen.symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

end OMA.TL

namespace OMA.TB
open OMA.T Relation

/-! ### a graph with unique in- and out-steps -/

theorem graph_cmp {α : Type} {r : α → α → Prop} (ho : ∀ a b c, r a b → r a c → b = c)
    (hi : ∀ a b c, r a c → r b c → a = b) {x y : α} (h : EqvGen r x y) :
    ReflTransGen r x y ∨ ReflTransGen r y x := by
  have hL : ∀ {a b c : α}, ReflTransGen r a c → ReflTransGen r b c →
      ReflTransGen r a b ∨ ReflTransGen r b a := by
    intro a b c h1 h2
    have h1' := reflTransGen_swap.2 h1
    have h2' := reflTransGen_swap.2 h2
    have hu : Relator.RightUnique (Function.swap r) := fun a b c h h' => hi b c a h h'
    rcases ReflTransGen.total_of_right_unique hu h1' h2' with h | h
    · exact Or.inr (reflTransGen_swap.1 h)
    · exact Or.inl (reflTransGen_swap.1 h)
  induction h with
  | rel a b h => exact Or.inl (.single h)
  | refl a => exact Or.inl .refl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 =>
    rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact hL h1 h2
    · exact ReflTransGen.total_of_right_unique (fun _ _ _ h h' => ho _ _ _ h h') h1 h2
    · exact Or.inr (h2.trans h1)

theorem graph_eq {α : Type} {r : α → α → Prop} (ho : ∀ a b c, r a b → r a c → b = c)
    (hi : ∀ a b c, r a c → r b c → a = b) {x y : α} (h : EqvGen r x y)
    (hx : ∀ z, ¬ r z x) (hy : ∀ z, ¬ r z y) : x = y := by
  rcases graph_cmp ho hi h with h | h
  · rcases h.cases_tail with h | ⟨c, _, h⟩
    · exact h.symm
    · exact absurd h (hy c)
  · rcases h.cases_tail with h | ⟨c, _, h⟩
    · exact h
    · exact absurd h (hx c)

/-! ### letters -/

section Letters
variable {J I S : Type} {N : ℕ}

def isX : Lt J I S N → Bool
  | .x => true
  | _ => false
def isY : Lt J I S N → Bool
  | .y => true
  | _ => false
def isD : Lt J I S N → Bool
  | .d _ => true
  | _ => false
def aL : Lt J I S N → Option J
  | .a j => some j
  | _ => none
def bL : Lt J I S N → Option I
  | .b i => some i
  | _ => none

/-- neither x nor y nor a d-letter -/
def Pl (c : Lt J I S N) : Prop := isX c = false ∧ isY c = false ∧ isD c = false
end Letters

section Words
variable {J I S : Type} (ms : List (Move J I S))

theorem mem_lams {P : Fin ms.length → Bool} {c : Lt J I S ms.length} :
    c ∈ lams ms P ↔ ∃ i, P i = true ∧ c = Lt.lam i := by
  simp only [lams, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩

theorem mem_rhos {P : Fin ms.length → Bool} {c : Lt J I S ms.length} :
    c ∈ rhos ms P ↔ ∃ i, P i = true ∧ c = Lt.rho i := by
  simp only [rhos, List.mem_reverse, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩, fun ⟨i, h, e⟩ => ⟨i, h, e.symm⟩⟩

theorem mem_hatA {l : List J} {c : Lt J I S ms.length} (h : c ∈ hatA ms l) :
    (∃ j, c = Lt.a j) ∨ ∃ i, c = Lt.lam i := by
  induction l with
  | nil => simp [hatA] at h
  | cons j l ih =>
    simp only [hatA, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact ih h
    · exact Or.inl ⟨j, h⟩
    · obtain ⟨i, _, h⟩ := (mem_lams ms).1 h
      exact Or.inr ⟨i, h⟩

theorem mem_hatB {l : List I} {c : Lt J I S ms.length} (h : c ∈ hatB ms l) :
    (∃ j, c = Lt.b j) ∨ ∃ i, c = Lt.rho i := by
  induction l with
  | nil => simp [hatB] at h
  | cons j l ih =>
    simp only [hatB, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · obtain ⟨i, _, h⟩ := (mem_rhos ms).1 h
      exact Or.inr ⟨i, h⟩
    · exact Or.inl ⟨j, h⟩
    · exact ih h

theorem pl_lams {P : Fin ms.length → Bool} : ∀ c ∈ lams ms P, Pl c := by
  intro c h
  obtain ⟨i, _, rfl⟩ := (mem_lams ms).1 h
  exact ⟨rfl, rfl, rfl⟩
theorem pl_rhos {P : Fin ms.length → Bool} : ∀ c ∈ rhos ms P, Pl c := by
  intro c h
  obtain ⟨i, _, rfl⟩ := (mem_rhos ms).1 h
  exact ⟨rfl, rfl, rfl⟩
theorem pl_hatA {l : List J} : ∀ c ∈ hatA ms l, Pl c := by
  intro c h
  rcases mem_hatA ms h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩
theorem pl_hatB {l : List I} : ∀ c ∈ hatB ms l, Pl c := by
  intro c h
  rcases mem_hatB ms h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨rfl, rfl, rfl⟩

theorem hatA_append (l l' : List J) : hatA ms (l ++ l') = hatA ms l' ++ hatA ms l := by
  induction l with
  | nil => simp [hatA]
  | cons j l ih => simp [hatA, ih]
theorem hatB_append (l l' : List I) : hatB ms (l ++ l') = hatB ms l ++ hatB ms l' := by
  induction l with
  | nil => simp [hatB]
  | cons j l ih => simp [hatB, ih]

/-- a-letters, read from the right end -/
def asL (w : Word ms) : List J := (w.filterMap aL).reverse
/-- b-letters, read from the left end -/
def bsR (w : Word ms) : List I := w.filterMap bL

theorem asL_append (v w : Word ms) : asL ms (v ++ w) = asL ms w ++ asL ms v := by
  simp [asL]
theorem bsR_append (v w : Word ms) : bsR ms (v ++ w) = bsR ms v ++ bsR ms w := by
  simp [bsR]
theorem asL_lams (P : Fin ms.length → Bool) : asL ms (lams ms P) = [] := by
  have : (lams ms P).filterMap aL = [] := List.filterMap_eq_nil_iff.2 (fun c hc => by
    obtain ⟨i, -, rfl⟩ := (mem_lams ms).1 hc
    rfl)
  simp [asL, this]
theorem bsR_rhos (P : Fin ms.length → Bool) : bsR ms (rhos ms P) = [] :=
  List.filterMap_eq_nil_iff.2 (fun c hc => by
    obtain ⟨i, -, rfl⟩ := (mem_rhos ms).1 hc
    rfl)
theorem asL_hatA (l : List J) : asL ms (hatA ms l) = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : hatA ms (j :: l) = hatA ms l ++ ([Lt.a j] ++ lams ms (fun _ => true)) := by simp [hatA]
    rw [h, asL_append, asL_append, asL_lams, ih]
    rfl
theorem bsR_hatB (l : List I) : bsR ms (hatB ms l) = l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    have h : hatB ms (j :: l) = rhos ms (fun _ => true) ++ ([Lt.b j] ++ hatB ms l) := by simp [hatB]
    rw [h, bsR_append, bsR_append, bsR_rhos, ih]
    rfl

theorem cmp_a {L L' : Word ms} {l l' : List J} (h : L ++ hatA ms l = L' ++ hatA ms l') :
    Cmp l l' := by
  have h := congrArg (asL ms) h
  rw [asL_append, asL_append, asL_hatA, asL_hatA] at h
  exact List.prefix_or_prefix_of_prefix (List.prefix_append _ _) (h.symm ▸ List.prefix_append _ _)
theorem cmp_b {R R' : Word ms} {l l' : List I} (h : hatB ms l ++ R = hatB ms l' ++ R') :
    Cmp l l' := by
  have h := congrArg (bsR ms) h
  rw [bsR_append, bsR_append, bsR_hatB, bsR_hatB] at h
  exact List.prefix_or_prefix_of_prefix (List.prefix_append _ _) (h.symm ▸ List.prefix_append _ _)

/-- `A lam_k Lam_{>k}` -/
def Lk (k : Fin ms.length) (A : Word ms) : Word ms := A ++ Lt.lam k :: lams ms (fun i => k < i)
/-- `R_{>k} rho_k B` -/
def Rk (k : Fin ms.length) (B : Word ms) : Word ms := rhos ms (fun i => k < i) ++ Lt.rho k :: B

theorem Lk_inj {k : Fin ms.length} {A A' : Word ms} (h : Lk ms k A = Lk ms k A') : A = A' :=
  List.append_cancel_right h
theorem Rk_inj {k : Fin ms.length} {A A' : Word ms} (h : Rk ms k A = Rk ms k A') : A = A' :=
  (List.cons.inj (List.append_cancel_left h)).2

theorem fin_split {n : ℕ} (k : Fin n) :
    ∃ s, List.finRange n = s ++ k :: (List.finRange n).filter (fun i => k < i) := by
  obtain ⟨s, t, h⟩ := List.append_of_mem (List.mem_finRange k)
  have hp := List.pairwise_lt_finRange n
  rw [h, List.pairwise_append, List.pairwise_cons] at hp
  obtain ⟨-, ⟨h2, -⟩, h3⟩ := hp
  refine ⟨s, ?_⟩
  have hs : s.filter (fun i => decide (k < i)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro i hi
    have := h3 i hi k (by simp)
    simpa using this.le
  have ht : t.filter (fun i => decide (k < i)) = t := by
    rw [List.filter_eq_self]
    intro i hi
    simpa using h2 i hi
  rw [h, List.filter_append, hs, List.filter_cons, ht]
  simp

theorem lams_split (k : Fin ms.length) : ∃ A, lams ms (fun _ => true) = Lk ms k A := by
  obtain ⟨s, hs⟩ := fin_split k
  refine ⟨s.map Lt.lam, ?_⟩
  have h : lams ms (fun _ => true) = (List.finRange ms.length).map Lt.lam := by
    simp [lams]
  rw [h, hs, List.map_append, List.map_cons]
  rfl
theorem rhos_split (k : Fin ms.length) : ∃ B, rhos ms (fun _ => true) = Rk ms k B := by
  obtain ⟨s, hs⟩ := fin_split k
  refine ⟨(s.map Lt.rho).reverse, ?_⟩
  have h : rhos ms (fun _ => true) = ((List.finRange ms.length).map Lt.rho).reverse := by
    simp [rhos]
  rw [h, hs, List.map_append, List.map_cons, List.reverse_append, List.reverse_cons,
    List.append_assoc]
  rfl

theorem Lk_exists (k : Fin ms.length) (l : List J) :
    ∃ A, lams ms (fun _ => true) ++ hatA ms l = Lk ms k A := by
  obtain ⟨A, hA⟩ := lams_split ms k
  cases l with
  | nil => exact ⟨A, by simpa [hatA] using hA⟩
  | cons j l =>
    refine ⟨lams ms (fun _ => true) ++ hatA ms l ++ Lt.a j :: A, ?_⟩
    have h : lams ms (fun _ => true) ++ hatA ms (j :: l) =
        lams ms (fun _ => true) ++ hatA ms l ++ [Lt.a j] ++ lams ms (fun _ => true) := by
      simp [hatA]
    rw [h]
    conv_lhs => rw [hA]
    rw [hA]
    simp [Lk]
theorem Rk_exists (k : Fin ms.length) (r : List I) :
    ∃ B, hatB ms r ++ rhos ms (fun _ => true) = Rk ms k B := by
  obtain ⟨B, hB⟩ := rhos_split ms k
  cases r with
  | nil => exact ⟨B, by simpa [hatB] using hB⟩
  | cons j r =>
    refine ⟨B ++ (Lt.b j :: hatB ms r ++ rhos ms (fun _ => true)), ?_⟩
    have h : hatB ms (j :: r) ++ rhos ms (fun _ => true) =
        rhos ms (fun _ => true) ++ (Lt.b j :: hatB ms r ++ rhos ms (fun _ => true)) := by
      simp [hatB]
    rw [h]
    generalize Lt.b j :: hatB ms r ++ rhos ms (fun _ => true) = Z
    rw [hB]
    simp [Rk]

/-! ### triples -/

/-- left part, d-letter, right part -/
abbrev Tr := Word ms × S × Word ms

def wd (T : Tr ms) : Word ms := T.1 ++ Lt.d T.2.1 :: T.2.2

/-- the window with `p_k` -/
def P (k : Fin ms.length) (A B : Word ms) : Tr ms :=
  (Lk ms k A ++ hatA ms (ms.get k).α, (ms.get k).t, Rk ms k B)
/-- the window with `p'_k` -/
def P' (k : Fin ms.length) (A B : Word ms) : Tr ms :=
  (Lk ms k A, (ms.get k).s, hatB ms (ms.get k).β ++ Rk ms k B)

/-- directed step on triples -/
def TS (T T' : Tr ms) : Prop := ∃ k A B,
  ((ms.get k).fwd = true ∧ T = P' ms k A B ∧ T' = P ms k A B) ∨
  ((ms.get k).fwd = false ∧ T = P ms k A B ∧ T' = P' ms k A B)

theorem ts_eqv (k : Fin ms.length) (A B : Word ms) : EqvGen (TS ms) (P ms k A B) (P' ms k A B) := by
  cases hf : (ms.get k).fwd
  · exact .rel _ _ ⟨k, A, B, Or.inr ⟨hf, rfl, rfl⟩⟩
  · exact .symm _ _ (.rel _ _ ⟨k, A, B, Or.inl ⟨hf, rfl, rfl⟩⟩)

/-- no d-letters outside the marked one -/
def Dt (T : Tr ms) : Prop := (∀ c ∈ T.1, isD c = false) ∧ ∀ c ∈ T.2.2, isD c = false

theorem dt_P {k : Fin ms.length} {A B : Word ms} :
    Dt ms (P ms k A B) ↔ (∀ c ∈ A, isD c = false) ∧ ∀ c ∈ B, isD c = false := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun c hc => h1 c (by simp [P, Lk, hc]), fun c hc => h2 c (by simp [P, Rk, hc])⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro c hc
      simp only [P, Lk, List.mem_append, List.mem_cons] at hc
      rcases hc with (hc | rfl | hc) | hc
      · exact h1 c hc
      · rfl
      · exact (pl_lams ms c hc).2.2
      · exact (pl_hatA ms c hc).2.2
    · intro c hc
      simp only [P, Rk, List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact (pl_rhos ms c hc).2.2
      · rfl
      · exact h2 c hc
theorem dt_P' {k : Fin ms.length} {A B : Word ms} :
    Dt ms (P' ms k A B) ↔ (∀ c ∈ A, isD c = false) ∧ ∀ c ∈ B, isD c = false := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun c hc => h1 c (by simp [P', Lk, hc]), fun c hc => h2 c (by simp [P', Rk, hc])⟩
  · rintro ⟨h1, h2⟩
    constructor
    · intro c hc
      simp only [P', Lk, List.mem_append, List.mem_cons] at hc
      rcases hc with hc | rfl | hc
      · exact h1 c hc
      · rfl
      · exact (pl_lams ms c hc).2.2
    · intro c hc
      simp only [P', Rk, List.mem_append, List.mem_cons] at hc
      rcases hc with hc | hc | rfl | hc
      · exact (pl_hatB ms c hc).2.2
      · exact (pl_rhos ms c hc).2.2
      · rfl
      · exact h2 c hc

theorem wd_inj {T T' : Tr ms} (h : Dt ms T) (e : wd ms T = wd ms T') : T = T' := by
  obtain ⟨L, s, R⟩ := T
  obtain ⟨L', s', R'⟩ := T'
  obtain ⟨h1, h2⟩ := h
  simp only [wd] at e h1 h2
  rcases List.append_eq_append_iff.1 e with ⟨t, rfl, e'⟩ | ⟨t, rfl, e'⟩
  · cases t with
    | nil => simp at e'; simp [e']
    | cons c t =>
      simp only [List.cons_append, List.cons.injEq] at e'
      have := h2 (Lt.d s') (by simp [e'.2])
      simp [isD] at this
  · cases t with
    | nil => simp at e'; simp [e']
    | cons c t =>
      simp only [List.cons_append, List.cons.injEq] at e'
      have := h1 (Lt.d s') (by simp [e'.1])
      simp [isD] at this

theorem mstep_P {U V w w' : Word ms} (h : MStep (sys ms U V) w w') :
    ∃ k A B, w = wd ms (P ms k A B) ∧ w' = wd ms (P' ms k A B) := by
  obtain ⟨k, A, B⟩ := h
  refine ⟨k, A, B, ?_, ?_⟩
  · simp [sys, wd, P, Lk, Rk, pw]
  · simp [sys, wd, P', Lk, Rk, pw']

theorem meq_P (U V : Word ms) (k : Fin ms.length) (A B : Word ms) :
    MEq (sys ms U V) (wd ms (P ms k A B)) (wd ms (P' ms k A B)) := by
  have h := MStep.mk (Q := sys ms U V) k A B
  have e1 : wd ms (P ms k A B) = A ++ (sys ms U V).lam (some k) :: (sys ms U V).p (some k) ++
      (sys ms U V).rho (some k) :: B := by simp [sys, wd, P, Lk, Rk, pw]
  have e2 : wd ms (P' ms k A B) = A ++ (sys ms U V).lam (some k) :: (sys ms U V).p' (some k) ++
      (sys ms U V).rho (some k) :: B := by simp [sys, wd, P', Lk, Rk, pw']
  rw [e1, e2]
  exact .rel _ _ h

theorem conv {U V w w' : Word ms} (h : MEq (sys ms U V) w w') :
    (∀ T, Dt ms T → w = wd ms T → ∃ T', Dt ms T' ∧ w' = wd ms T' ∧ EqvGen (TS ms) T T') ∧
    (∀ T', Dt ms T' → w' = wd ms T' → ∃ T, Dt ms T ∧ w = wd ms T ∧ EqvGen (TS ms) T T') := by
  induction h with
  | rel w w' h =>
    obtain ⟨k, A, B, rfl, rfl⟩ := mstep_P ms h
    constructor
    · intro T hT e
      obtain rfl := wd_inj ms hT e.symm
      exact ⟨_, (dt_P' ms).2 ((dt_P ms).1 hT), rfl, ts_eqv ms k A B⟩
    · intro T hT e
      obtain rfl := wd_inj ms hT e.symm
      exact ⟨_, (dt_P ms).2 ((dt_P' ms).1 hT), rfl, ts_eqv ms k A B⟩
  | refl w => exact ⟨fun T hT e => ⟨T, hT, e, .refl _⟩, fun T hT e => ⟨T, hT, e, .refl _⟩⟩
  | symm w w' _ ih =>
    constructor
    · intro T hT e
      obtain ⟨T', h1, h2, h3⟩ := ih.2 T hT e
      exact ⟨T', h1, h2, .symm _ _ h3⟩
    · intro T hT e
      obtain ⟨T', h1, h2, h3⟩ := ih.1 T hT e
      exact ⟨T', h1, h2, .symm _ _ h3⟩
  | trans w1 w2 w3 _ _ ih1 ih2 =>
    constructor
    · intro T hT e
      obtain ⟨T', h1, h2, h3⟩ := ih1.1 T hT e
      obtain ⟨T'', h1, h2, h4⟩ := ih2.1 T' h1 h2
      exact ⟨T'', h1, h2, .trans _ _ _ h3 h4⟩
    · intro T hT e
      obtain ⟨T', h1, h2, h3⟩ := ih2.2 T hT e
      obtain ⟨T'', h1, h2, h4⟩ := ih1.2 T' h1 h2
      exact ⟨T'', h1, h2, .trans _ _ _ h4 h3⟩

theorem meq_iff (U V : Word ms) {T T' : Tr ms} (hT : Dt ms T) (hT' : Dt ms T') :
    MEq (sys ms U V) (wd ms T) (wd ms T') ↔ EqvGen (TS ms) T T' := by
  constructor
  · intro h
    obtain ⟨T'', h1, h2, h3⟩ := (conv ms h).1 T hT rfl
    rwa [wd_inj ms hT' h2]
  · intro h
    clear hT hT'
    induction h with
    | rel a b h =>
      obtain ⟨k, A, B, ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩⟩ := h
      · exact .symm _ _ (meq_P ms U V k A B)
      · exact meq_P ms U V k A B
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ### unique out- and in-steps -/

variable {ms}

theorem compat_get (hrev : Rev ms) {k k' : Fin ms.length} (h : k < k') :
    Compat (ms.get k) (ms.get k') := List.pairwise_iff_get.1 hrev.1 k k' h

theorem PP (hrev : Rev ms) {k k' : Fin ms.length} {A B A' B' : Word ms}
    (h : P ms k A B = P ms k' A' B') (hf : (ms.get k).fwd = (ms.get k').fwd) :
    k = k' ∧ A = A' ∧ B = B' := by
  simp only [P, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · have := (compat_get hrev hlt).1 h2 (cmp_a ms h1)
    rw [this.1, this.2] at hf
    cases hf
  · exact ⟨rfl, Lk_inj ms (List.append_cancel_right h1), Rk_inj ms h3⟩
  · have := (compat_get hrev hlt).1 h2.symm (cmp_a ms h1.symm)
    rw [this.1, this.2] at hf
    cases hf

theorem PP' (hrev : Rev ms) {k k' : Fin ms.length} {A B A' B' : Word ms}
    (h : P' ms k A B = P' ms k' A' B') (hf : (ms.get k).fwd = (ms.get k').fwd) :
    k = k' ∧ A = A' ∧ B = B' := by
  simp only [P', Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · have := (compat_get hrev hlt).2 h2 (cmp_b ms h3)
    rw [this.1, this.2] at hf
    cases hf
  · exact ⟨rfl, Lk_inj ms h1, Rk_inj ms (List.append_cancel_left h3)⟩
  · have := (compat_get hrev hlt).2 h2.symm (cmp_b ms h3.symm)
    rw [this.1, this.2] at hf
    cases hf

theorem PQ (hrev : Rev ms) {k k' : Fin ms.length} {A B A' B' : Word ms}
    (h : P ms k A B = P' ms k' A' B') : (ms.get k).fwd = (ms.get k').fwd := by
  by_contra hf
  exact hrev.2.1 _ (List.get_mem ms k) _ (List.get_mem ms k') hf (congrArg (fun T => T.2.1) h)

theorem out_unique (hrev : Rev ms) (a b c : Tr ms) (h : TS ms a b) (h' : TS ms a c) : b = c := by
  obtain ⟨k, A, B, ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩⟩ := h <;>
  obtain ⟨k', A', B', ⟨hf', e, rfl⟩ | ⟨hf', e, rfl⟩⟩ := h'
  · obtain ⟨rfl, rfl, rfl⟩ := PP' hrev e (hf.trans hf'.symm)
    rfl
  · have := PQ hrev e.symm
    rw [hf, hf'] at this
    cases this
  · have := PQ hrev e
    rw [hf, hf'] at this
    cases this
  · obtain ⟨rfl, rfl, rfl⟩ := PP hrev e (hf.trans hf'.symm)
    rfl

theorem in_unique (hrev : Rev ms) (a b c : Tr ms) (h : TS ms a c) (h' : TS ms b c) : a = b := by
  obtain ⟨k, A, B, ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩⟩ := h <;>
  obtain ⟨k', A', B', ⟨hf', rfl, e⟩ | ⟨hf', rfl, e⟩⟩ := h'
  · obtain ⟨rfl, rfl, rfl⟩ := PP hrev e (hf.trans hf'.symm)
    rfl
  · have := PQ hrev e
    rw [hf, hf'] at this
    cases this
  · have := PQ hrev e.symm
    rw [hf, hf'] at this
    cases this
  · obtain ⟨rfl, rfl, rfl⟩ := PP' hrev e (hf.trans hf'.symm)
    rfl

theorem no_in (hrev : Rev ms) (k : Fin ms.length) (A : Word ms) (T : Tr ms) :
    ¬ TS ms T (Lk ms k A ++ hatA ms (ms.get k).α, (ms.get k).t, rhos ms (fun i => k < i)) := by
  rintro ⟨k', A', B', ⟨hf, -, e⟩ | ⟨hf, -, e⟩⟩
  · simp only [P, Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have hm : Lt.rho k' ∈ rhos ms (fun i => k < i) := by rw [h3]; simp [Rk]
    obtain ⟨i, hi, hi'⟩ := (mem_rhos ms).1 hm
    obtain rfl : k' = i := by simpa using hi'
    have := (compat_get hrev (by simpa using hi)).1 h2 (cmp_a ms h1)
    rw [this.2] at hf
    cases hf
  · simp only [P', Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have h := congrArg (bsR ms) h3
    rw [bsR_rhos, bsR_append, bsR_hatB] at h
    exact (hrev.2.2 _ (List.get_mem ms k')).2 (List.append_eq_nil_iff.1 h.symm).1

theorem no_in' (hrev : Rev ms) (k : Fin ms.length) (B : Word ms) (T : Tr ms) :
    ¬ TS ms T (lams ms (fun i => k < i), (ms.get k).s, hatB ms (ms.get k).β ++ Rk ms k B) := by
  rintro ⟨k', A', B', ⟨hf, -, e⟩ | ⟨hf, -, e⟩⟩
  · simp only [P, Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have h := congrArg (asL ms) h1
    rw [asL_lams, asL_append, asL_hatA] at h
    exact (hrev.2.2 _ (List.get_mem ms k')).1 (List.append_eq_nil_iff.1 h.symm).1
  · simp only [P', Prod.mk.injEq] at e
    obtain ⟨h1, h2, h3⟩ := e
    have hm : Lt.lam k' ∈ lams ms (fun i => k < i) := by rw [h1]; simp [Lk]
    obtain ⟨i, hi, hi'⟩ := (mem_lams ms).1 hm
    obtain rfl : k' = i := by simpa using hi'
    have := (compat_get hrev (by simpa using hi)).2 h2 (cmp_b ms h3)
    rw [this.2] at hf
    cases hf

/-! ### the letters x and y -/

variable (ms)

/-- up to the last x, reversed -/
def gx (L : Word ms) : Word ms := L.reverse.dropWhile (fun c => !isX c)
/-- after the last x -/
def kx (L : Word ms) : Word ms := (L.reverse.takeWhile (fun c => !isX c)).reverse
/-- from the first y on -/
def gy (R : Word ms) : Word ms := R.dropWhile (fun c => !isY c)
/-- before the first y -/
def ky (R : Word ms) : Word ms := R.takeWhile (fun c => !isY c)

theorem gx_append {A W : Word ms} (h : ∀ c ∈ W, isX c = false) : gx ms (A ++ W) = gx ms A := by
  rw [gx, List.reverse_append, List.dropWhile_append_of_pos]
  · rfl
  · intro c hc
    simp [h c (List.mem_reverse.1 hc)]
theorem kx_append {A W : Word ms} (h : ∀ c ∈ W, isX c = false) :
    kx ms (A ++ W) = kx ms A ++ W := by
  rw [kx, List.reverse_append, List.takeWhile_append_of_pos]
  · simp [kx]
  · intro c hc
    simp [h c (List.mem_reverse.1 hc)]
theorem gy_append {B W : Word ms} (h : ∀ c ∈ W, isY c = false) : gy ms (W ++ B) = gy ms B := by
  rw [gy, List.dropWhile_append_of_pos]
  · rfl
  · intro c hc
    simp [h c hc]
theorem ky_append {B W : Word ms} (h : ∀ c ∈ W, isY c = false) :
    ky ms (W ++ B) = W ++ ky ms B := by
  rw [ky, List.takeWhile_append_of_pos]
  · rfl
  · intro c hc
    simp [h c hc]

theorem gx_x {A W : Word ms} (h : ∀ c ∈ W, isX c = false) :
    gx ms (A ++ Lt.x :: W) = Lt.x :: A.reverse := by
  have : A ++ Lt.x :: W = (A ++ [Lt.x]) ++ W := by simp
  rw [this, gx_append ms h]
  simp [gx, isX]
theorem kx_x {A W : Word ms} (h : ∀ c ∈ W, isX c = false) : kx ms (A ++ Lt.x :: W) = W := by
  have : A ++ Lt.x :: W = (A ++ [Lt.x]) ++ W := by simp
  rw [this, kx_append ms h]
  simp [kx, isX]
theorem gy_y {B W : Word ms} (h : ∀ c ∈ W, isY c = false) :
    gy ms (W ++ Lt.y :: B) = Lt.y :: B := by
  rw [gy_append ms h]
  simp [gy, isY]
theorem ky_y {B W : Word ms} (h : ∀ c ∈ W, isY c = false) : ky ms (W ++ Lt.y :: B) = W := by
  rw [ky_append ms h]
  simp [ky, isY]
theorem gx_free {W : Word ms} (h : ∀ c ∈ W, isX c = false) : gx ms W = [] := by
  have := gx_append ms (A := []) h
  simpa [gx] using this
theorem gy_free {W : Word ms} (h : ∀ c ∈ W, isY c = false) : gy ms W = [] := by
  have := gy_append ms (B := []) h
  simpa [gy] using this

theorem Lw_x (k : Fin ms.length) :
    ∀ c ∈ (Lt.lam k :: lams ms (fun i => k < i) : Word ms), isX c = false := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · rfl
  · exact (pl_lams ms c hc).1

/-- what lies between the last x and the first y -/
def st (T : Tr ms) : Tr ms := (kx ms T.1, T.2.1, ky ms T.2.2)

theorem gx_Lk (k : Fin ms.length) (A : Word ms) : gx ms (Lk ms k A) = gx ms A :=
  gx_append ms (Lw_x ms k)
theorem kx_Lk (k : Fin ms.length) (A : Word ms) : kx ms (Lk ms k A) = Lk ms k (kx ms A) :=
  kx_append ms (Lw_x ms k)
theorem Rk_eq (k : Fin ms.length) (B : Word ms) :
    Rk ms k B = (rhos ms (fun i => k < i) ++ [Lt.rho k]) ++ B := by simp [Rk]
theorem Rw_y (k : Fin ms.length) :
    ∀ c ∈ (rhos ms (fun i => k < i) ++ [Lt.rho k] : Word ms), isY c = false := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact (pl_rhos ms c hc).2.1
  · rw [List.mem_singleton.1 hc]; rfl
theorem gy_Rk (k : Fin ms.length) (A : Word ms) : gy ms (Rk ms k A) = gy ms A := by
  rw [Rk_eq, gy_append ms (Rw_y ms k)]
theorem ky_Rk (k : Fin ms.length) (A : Word ms) : ky ms (Rk ms k A) = Rk ms k (ky ms A) := by
  rw [Rk_eq, ky_append ms (Rw_y ms k), ← Rk_eq]

theorem st_P (k : Fin ms.length) (A B : Word ms) :
    st ms (P ms k A B) = P ms k (kx ms A) (ky ms B) := by
  simp only [st, P, ky_Rk, kx_append ms (fun c hc => (pl_hatA ms c hc).1), kx_Lk]
theorem st_P' (k : Fin ms.length) (A B : Word ms) :
    st ms (P' ms k A B) = P' ms k (kx ms A) (ky ms B) := by
  simp only [st, P', ky_Rk, ky_append ms (fun c hc => (pl_hatB ms c hc).2.1), kx_Lk]

theorem inv {T T' : Tr ms} (h : EqvGen (TS ms) T T') : gx ms T.1 = gx ms T'.1 ∧
    gy ms T.2.2 = gy ms T'.2.2 ∧ EqvGen (TS ms) (st ms T) (st ms T') := by
  induction h with
  | rel a b h =>
    obtain ⟨k, A, B, h⟩ := h
    have e1 : gx ms (P ms k A B).1 = gx ms (P' ms k A B).1 := by
      simp only [P, P', gx_append ms (fun c hc => (pl_hatA ms c hc).1)]
    have e2 : gy ms (P ms k A B).2.2 = gy ms (P' ms k A B).2.2 := by
      simp only [P, P', gy_append ms (fun c hc => (pl_hatB ms c hc).2.1)]
    rcases h with ⟨hf, rfl, rfl⟩ | ⟨hf, rfl, rfl⟩
    · exact ⟨e1.symm, e2.symm, .rel _ _ ⟨k, kx ms A, ky ms B, Or.inl ⟨hf, st_P' .., st_P ..⟩⟩⟩
    · exact ⟨e1, e2, .rel _ _ ⟨k, kx ms A, ky ms B, Or.inr ⟨hf, st_P .., st_P' ..⟩⟩⟩
  | refl a => exact ⟨rfl, rfl, .refl _⟩
  | symm a b _ ih => exact ⟨ih.1.symm, ih.2.1.symm, .symm _ _ ih.2.2⟩
  | trans a b c _ _ ih1 ih2 =>
    exact ⟨ih1.1.trans ih2.1, ih1.2.1.trans ih2.2.1, .trans _ _ _ ih1.2.2 ih2.2.2⟩

end Words

/-! ### typing -/

section Typing
variable {X : Type} {src tgt : X → Bool}

theorem isPath_append {w w' : List X} : ∀ {b m b' : Bool}, IsPath src tgt b w m →
    IsPath src tgt m w' b' → IsPath src tgt b (w ++ w') b' := by
  induction w with
  | nil => intro b m b' h h'; simp only [IsPath] at h; subst h; exact h'
  | cons c w ih => intro b m b' h h'; exact ⟨h.1, ih h.2 h'⟩

theorem isPath_const {b : Bool} {w : List X} (h : ∀ c ∈ w, src c = b ∧ tgt c = b) :
    IsPath src tgt b w b := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    refine ⟨(h c (by simp)).1, ?_⟩
    rw [(h c (by simp)).2]
    exact ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc')

theorem path_true {w : List X} {b : Bool} (h : IsPath src tgt true w b)
    (hu : ∀ c ∈ w, ¬ (src c = true ∧ tgt c = false)) :
    b = true ∧ ∀ c ∈ w, src c = true ∧ tgt c = true := by
  induction w with
  | nil => exact ⟨h.symm, by simp⟩
  | cons c w ih =>
    obtain ⟨h1, h2⟩ := h
    have h3 : tgt c = true := by
      have := hu c (by simp)
      simpa [h1] using this
    rw [h3] at h2
    obtain ⟨h4, h5⟩ := ih h2 fun c' hc' => hu c' (List.mem_cons_of_mem _ hc')
    refine ⟨h4, fun c' hc' => ?_⟩
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact ⟨h1, h3⟩
    · exact h5 c' hc'

theorem path_false {w : List X} (h : IsPath src tgt false w false)
    (hu : ∀ c ∈ w, ¬ (src c = true ∧ tgt c = false)) : ∀ c ∈ w, src c = false ∧ tgt c = false := by
  induction w with
  | nil => simp
  | cons c w ih =>
    obtain ⟨h1, h2⟩ := h
    have hu' : ∀ c ∈ w, ¬ (src c = true ∧ tgt c = false) :=
      fun c' hc' => hu c' (List.mem_cons_of_mem _ hc')
    cases h3 : tgt c with
    | true =>
      rw [h3] at h2
      exact absurd (path_true h2 hu').1 (by simp)
    | false =>
      rw [h3] at h2
      intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ⟨h1, h3⟩
      · exact ih h2 hu' c' hc'

theorem path_split {w : List X} (h : IsPath src tgt false w true)
    (hu : ∀ c ∈ w, ¬ (src c = true ∧ tgt c = false)) : ∃ L c R, w = L ++ c :: R ∧
      (src c = false ∧ tgt c = true) ∧ (∀ c ∈ L, src c = false ∧ tgt c = false) ∧
      ∀ c ∈ R, src c = true ∧ tgt c = true := by
  induction w with
  | nil => simp [IsPath] at h
  | cons c w ih =>
    obtain ⟨h1, h2⟩ := h
    have hu' : ∀ c ∈ w, ¬ (src c = true ∧ tgt c = false) :=
      fun c' hc' => hu c' (List.mem_cons_of_mem _ hc')
    cases h3 : tgt c with
    | true =>
      rw [h3] at h2
      exact ⟨[], c, w, rfl, ⟨h1, h3⟩, by simp, (path_true h2 hu').2⟩
    | false =>
      rw [h3] at h2
      obtain ⟨L, c', R, rfl, h4, h5, h6⟩ := ih h2 hu'
      refine ⟨c :: L, c', R, rfl, h4, ?_, h6⟩
      intro c'' hc''
      rcases List.mem_cons.1 hc'' with rfl | hc''
      · exact ⟨h1, h3⟩
      · exact h5 c'' hc''
end Typing

section LtTyping
variable {J I S : Type} {N : ℕ}
theorem isD_ff {c : Lt J I S N} (h : lsrc c = false ∧ ltgt c = false) : isD c = false := by
  cases c <;> simp_all [lsrc, ltgt, isD]
theorem isD_tt {c : Lt J I S N} (h : lsrc c = true ∧ ltgt c = true) : isD c = false := by
  cases c <;> simp_all [lsrc, ltgt, isD]
theorem isD_ft {c : Lt J I S N} (h : lsrc c = false ∧ ltgt c = true) : ∃ s, c = Lt.d s := by
  cases c <;> simp_all [lsrc, ltgt]
theorem isX_of {c : Lt J I S N} (h : c ≠ .x) : isX c = false := by
  cases c <;> simp_all [isX]
theorem isY_of {c : Lt J I S N} (h : c ≠ .y) : isY c = false := by
  cases c <;> simp_all [isY]
end LtTyping

section Main
variable {J I S : Type} (ms : List (Move J I S))

theorem ty_lams {P : Fin ms.length → Bool} :
    ∀ c ∈ lams ms P, lsrc c = false ∧ ltgt c = false := by
  intro c h
  obtain ⟨i, _, rfl⟩ := (mem_lams ms).1 h
  exact ⟨rfl, rfl⟩
theorem ty_rhos {P : Fin ms.length → Bool} :
    ∀ c ∈ rhos ms P, lsrc c = true ∧ ltgt c = true := by
  intro c h
  obtain ⟨i, _, rfl⟩ := (mem_rhos ms).1 h
  exact ⟨rfl, rfl⟩
theorem ty_hatA {l : List J} : ∀ c ∈ hatA ms l, lsrc c = false ∧ ltgt c = false := by
  intro c h
  rcases mem_hatA ms h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨rfl, rfl⟩
theorem ty_hatB {l : List I} : ∀ c ∈ hatB ms l, lsrc c = true ∧ ltgt c = true := by
  intro c h
  rcases mem_hatB ms h with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- a word `L d R` with typed sides -/
theorem path_mk {L R : Word ms} {s : S} (hL : ∀ c ∈ L, lsrc c = false ∧ ltgt c = false)
    (hR : ∀ c ∈ R, lsrc c = true ∧ ltgt c = true) :
    IsPath lsrc ltgt false (L ++ Lt.d s :: R) true ∧
      ∀ c ∈ L ++ Lt.d s :: R, ¬ (lsrc c = true ∧ ltgt c = false) := by
  refine ⟨isPath_append (isPath_const hL) ⟨rfl, isPath_const hR⟩, ?_⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · simp [hL c hc]
  · rcases List.mem_cons.1 hc with rfl | hc
    · simp [lsrc]
    · simp [hR c hc]

theorem cw_eq (c : Cfg J I S) : cw ms c = (lams ms (fun _ => true) ++ hatA ms c.1) ++
    Lt.d c.2.1 :: (hatB ms c.2.2 ++ rhos ms (fun _ => true)) := by simp [cw]
theorem pw_eq (k : Fin ms.length) : pw ms k = (lams ms (fun i => k < i) ++ hatA ms (ms.get k).α) ++
    Lt.d (ms.get k).t :: rhos ms (fun i => k < i) := by simp [pw]
theorem pw'_eq (k : Fin ms.length) : pw' ms k = lams ms (fun i => k < i) ++
    Lt.d (ms.get k).s :: (hatB ms (ms.get k).β ++ rhos ms (fun i => k < i)) := by simp [pw']

theorem all_append {X : Type} {p : X → Prop} {A B : List X} (hA : ∀ c ∈ A, p c)
    (hB : ∀ c ∈ B, p c) : ∀ c ∈ A ++ B, p c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact hA c hc
  · exact hB c hc

theorem cw_path (c : Cfg J I S) : IsPath lsrc ltgt false (cw ms c) true := by
  rw [cw_eq]
  exact (path_mk ms (all_append (ty_lams ms) (ty_hatA ms)) (all_append (ty_hatB ms) (ty_rhos ms))).1

theorem cw_letters (c : Cfg J I S) :
    ∀ e ∈ cw ms c, e ≠ .x ∧ e ≠ .y ∧ ¬ (lsrc e = true ∧ ltgt e = false) := by
  intro e he
  have h3 := (path_mk ms (s := c.2.1) (all_append (ty_lams ms) (ty_hatA ms))
    (all_append (ty_hatB ms) (ty_rhos ms))).2 e (cw_eq ms c ▸ he)
  refine ⟨?_, ?_, h3⟩
  all_goals
    rintro rfl
    rw [cw_eq] at he
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or] at he
    rcases he with (he | he) | he | he
  · exact absurd (pl_lams ms _ he).1 (by simp [isX])
  · exact absurd (pl_hatA ms _ he).1 (by simp [isX])
  · exact absurd (pl_hatB ms _ he).1 (by simp [isX])
  · exact absurd (pl_rhos ms _ he).1 (by simp [isX])
  · exact absurd (pl_lams ms _ he).2.1 (by simp [isY])
  · exact absurd (pl_hatA ms _ he).2.1 (by simp [isY])
  · exact absurd (pl_hatB ms _ he).2.1 (by simp [isY])
  · exact absurd (pl_rhos ms _ he).2.1 (by simp [isY])

/-! ### configurations -/

def Tc (c : Cfg J I S) : Tr ms :=
  (lams ms (fun _ => true) ++ hatA ms c.1, c.2.1, hatB ms c.2.2 ++ rhos ms (fun _ => true))

theorem cw_Tc (c : Cfg J I S) : cw ms c = wd ms (Tc ms c) := cw_eq ms c

theorem dt_Tc (c : Cfg J I S) : Dt ms (Tc ms c) :=
  ⟨fun e he => isD_ff (all_append (ty_lams ms) (ty_hatA ms) e he),
    fun e he => isD_tt (all_append (ty_hatB ms) (ty_rhos ms) e he)⟩

theorem rdA {l α : List J} {L : Word ms}
    (h : lams ms (fun _ => true) ++ hatA ms l = L ++ hatA ms α) :
    ∃ l', l = α ++ l' ∧ lams ms (fun _ => true) ++ hatA ms l' = L := by
  have h1 := congrArg (asL ms) h
  rw [asL_append, asL_append, asL_hatA, asL_hatA, asL_lams, List.append_nil] at h1
  refine ⟨_, h1, ?_⟩
  rw [h1, hatA_append, ← List.append_assoc] at h
  exact List.append_cancel_right h
theorem rdB {l α : List I} {L : Word ms}
    (h : hatB ms l ++ rhos ms (fun _ => true) = hatB ms α ++ L) :
    ∃ l', l = α ++ l' ∧ hatB ms l' ++ rhos ms (fun _ => true) = L := by
  have h1 := congrArg (bsR ms) h
  rw [bsR_append, bsR_append, bsR_hatB, bsR_hatB, bsR_rhos, List.append_nil] at h1
  refine ⟨_, h1, ?_⟩
  rw [h1, hatB_append, List.append_assoc] at h
  exact List.append_cancel_left h

theorem Tc_inj {c c' : Cfg J I S} (h : Tc ms c = Tc ms c') : c = c' := by
  obtain ⟨l, s, r⟩ := c
  obtain ⟨l', s', r'⟩ := c'
  simp only [Tc, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  have h1 := congrArg (asL ms) h1
  have h3 := congrArg (bsR ms) h3
  rw [asL_append, asL_append, asL_hatA, asL_hatA, asL_lams, List.append_nil, List.append_nil] at h1
  rw [bsR_append, bsR_append, bsR_hatB, bsR_hatB, bsR_rhos, List.append_nil, List.append_nil] at h3
  rw [h1, h3]

/-- windows around configurations -/
theorem Tc_P {k : Fin ms.length} {A B : Word ms} {c : Cfg J I S} (h : Tc ms c = P ms k A B) :
    ∃ l r, c = ((ms.get k).α ++ l, (ms.get k).t, r) ∧
      P' ms k A B = Tc ms (l, (ms.get k).s, (ms.get k).β ++ r) := by
  obtain ⟨l, s, r⟩ := c
  simp only [Tc, P, Prod.mk.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  obtain ⟨l', rfl, h4⟩ := rdA ms h1
  refine ⟨l', r, rfl, ?_⟩
  simp only [Tc, P', hatB_append, List.append_assoc, h4, h3]
theorem Tc_P' {k : Fin ms.length} {A B : Word ms} {c : Cfg J I S} (h : Tc ms c = P' ms k A B) :
    ∃ l r, c = (l, (ms.get k).s, (ms.get k).β ++ r) ∧
      P ms k A B = Tc ms ((ms.get k).α ++ l, (ms.get k).t, r) := by
  obtain ⟨l, s, r⟩ := c
  simp only [Tc, P', Prod.mk.injEq] at h
  obtain ⟨h1, rfl, h3⟩ := h
  obtain ⟨r', rfl, h4⟩ := rdB ms h3
  refine ⟨l, r', rfl, ?_⟩
  simp only [Tc, P, hatA_append, ← List.append_assoc, h1, h4]

theorem P_Tc (k : Fin ms.length) (l : List J) (r : List I) : ∃ A B,
    Tc ms ((ms.get k).α ++ l, (ms.get k).t, r) = P ms k A B ∧
    Tc ms (l, (ms.get k).s, (ms.get k).β ++ r) = P' ms k A B := by
  obtain ⟨A, hA⟩ := Lk_exists ms k l
  obtain ⟨B, hB⟩ := Rk_exists ms k r
  refine ⟨A, B, ?_, ?_⟩
  · simp only [Tc, P, hatA_append, ← List.append_assoc, hA, hB]
  · simp only [Tc, P', hatB_append, List.append_assoc, hA, hB]

theorem step_ts {c c' : Cfg J I S} (h : Step ms c c') : TS ms (Tc ms c) (Tc ms c') := by
  cases h with
  | right m hm hf l r =>
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hm
    obtain ⟨A, B, h1, h2⟩ := P_Tc ms k l r
    exact ⟨k, A, B, Or.inl ⟨hf, h2, h1⟩⟩
  | left m hm hf l r =>
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hm
    obtain ⟨A, B, h1, h2⟩ := P_Tc ms k l r
    exact ⟨k, A, B, Or.inr ⟨hf, h1, h2⟩⟩

theorem ts_out {c : Cfg J I S} {T : Tr ms} (h : TS ms (Tc ms c) T) :
    ∃ c', T = Tc ms c' ∧ Step ms c c' := by
  obtain ⟨k, A, B, ⟨hf, h, rfl⟩ | ⟨hf, h, rfl⟩⟩ := h
  · obtain ⟨l, r, rfl, h'⟩ := Tc_P' ms h
    exact ⟨_, h', .right _ (List.get_mem ms k) hf l r⟩
  · obtain ⟨l, r, rfl, h'⟩ := Tc_P ms h
    exact ⟨_, h', .left _ (List.get_mem ms k) hf l r⟩
theorem ts_in {c : Cfg J I S} {T : Tr ms} (h : TS ms T (Tc ms c)) :
    ∃ c', T = Tc ms c' ∧ Step ms c' c := by
  obtain ⟨k, A, B, ⟨hf, rfl, h⟩ | ⟨hf, rfl, h⟩⟩ := h
  · obtain ⟨l, r, rfl, h'⟩ := Tc_P ms h
    exact ⟨_, h', .right _ (List.get_mem ms k) hf l r⟩
  · obtain ⟨l, r, rfl, h'⟩ := Tc_P' ms h
    exact ⟨_, h', .left _ (List.get_mem ms k) hf l r⟩

theorem eqv_out {T T' : Tr ms} (h : EqvGen (TS ms) T T') :
    (∀ c, T = Tc ms c → ∃ c', T' = Tc ms c' ∧ EqvGen (Step ms) c c') ∧
    (∀ c, T' = Tc ms c → ∃ c', T = Tc ms c' ∧ EqvGen (Step ms) c' c) := by
  induction h with
  | rel a b h =>
    constructor
    · rintro c rfl
      obtain ⟨c', h1, h2⟩ := ts_out ms h
      exact ⟨c', h1, .rel _ _ h2⟩
    · rintro c rfl
      obtain ⟨c', h1, h2⟩ := ts_in ms h
      exact ⟨c', h1, .rel _ _ h2⟩
  | refl a => exact ⟨fun c h => ⟨c, h, .refl _⟩, fun c h => ⟨c, h, .refl _⟩⟩
  | symm a b _ ih =>
    constructor
    · intro c h
      obtain ⟨c', h1, h2⟩ := ih.2 c h
      exact ⟨c', h1, .symm _ _ h2⟩
    · intro c h
      obtain ⟨c', h1, h2⟩ := ih.1 c h
      exact ⟨c', h1, .symm _ _ h2⟩
  | trans a b d _ _ ih1 ih2 =>
    constructor
    · intro c h
      obtain ⟨c', h1, h2⟩ := ih1.1 c h
      obtain ⟨c'', h3, h4⟩ := ih2.1 c' h1
      exact ⟨c'', h3, .trans _ _ _ h2 h4⟩
    · intro c h
      obtain ⟨c', h1, h2⟩ := ih2.2 c h
      obtain ⟨c'', h3, h4⟩ := ih1.2 c' h1
      exact ⟨c'', h3, .trans _ _ _ h4 h2⟩

theorem meq_cw (U V : Word ms) (c c' : Cfg J I S) :
    MEq (sys ms U V) (cw ms c) (cw ms c') ↔ EqvGen (Step ms) c c' := by
  rw [cw_Tc, cw_Tc, meq_iff ms U V (dt_Tc ms c) (dt_Tc ms c')]
  constructor
  · intro h
    obtain ⟨c'', h1, h2⟩ := (eqv_out ms h).1 c rfl
    rwa [Tc_inj ms h1]
  · intro h
    induction h with
    | rel a b h => exact .rel _ _ (step_ts ms h)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-! ### the system is good -/

theorem split_word {U : Word ms} (hU : IsPath lsrc ltgt false U true)
    (hU' : ∀ c ∈ U, c ≠ .x ∧ c ≠ .y ∧ ¬ (lsrc c = true ∧ ltgt c = false)) :
    ∃ L s R, U = L ++ Lt.d s :: R ∧ (∀ c ∈ L, Pl c) ∧ ∀ c ∈ R, Pl c := by
  obtain ⟨L, c, R, rfl, h1, h2, h3⟩ := path_split hU fun c hc => (hU' c hc).2.2
  obtain ⟨s, rfl⟩ := isD_ft h1
  refine ⟨L, s, R, rfl, fun c hc => ?_, fun c hc => ?_⟩
  · have := hU' c (by simp [hc])
    exact ⟨isX_of this.1, isY_of this.2.1, isD_ff (h2 c hc)⟩
  · have := hU' c (by simp [hc])
    exact ⟨isX_of this.1, isY_of this.2.1, isD_tt (h3 c hc)⟩

theorem w1 (k : Fin ms.length) (A : Word ms) : A ++ Lt.lam k :: pw ms k =
    wd ms (Lk ms k A ++ hatA ms (ms.get k).α, (ms.get k).t, rhos ms (fun i => k < i)) := by
  simp [pw, wd, Lk]
theorem w2 (k : Fin ms.length) (B : Word ms) : pw' ms k ++ Lt.rho k :: B =
    wd ms (lams ms (fun i => k < i), (ms.get k).s, hatB ms (ms.get k).β ++ Rk ms k B) := by
  simp [pw', wd, Rk]

theorem dt1 (k : Fin ms.length) {A : Word ms} (hA : ∀ c ∈ A, isD c = false) :
    Dt ms (Lk ms k A ++ hatA ms (ms.get k).α, (ms.get k).t, rhos ms (fun i => k < i)) :=
  ⟨((dt_P ms (k := k) (B := [])).2 ⟨hA, by simp⟩).1, fun c hc => (pl_rhos ms c hc).2.2⟩
theorem dt2 (k : Fin ms.length) {B : Word ms} (hB : ∀ c ∈ B, isD c = false) :
    Dt ms (lams ms (fun i => k < i), (ms.get k).s, hatB ms (ms.get k).β ++ Rk ms k B) :=
  ⟨fun c hc => (pl_lams ms c hc).2.2, ((dt_P' ms (k := k) (A := [])).2 ⟨by simp, hB⟩).2⟩

theorem dt3 {A L R B : Word ms} {s : S} (hA : ∀ c ∈ A, isD c = false) (hB : ∀ c ∈ B, isD c = false)
    (hL : ∀ c ∈ L, Pl c) (hR : ∀ c ∈ R, Pl c) :
    Dt ms (A ++ Lt.x :: L, s, R ++ Lt.y :: B) := by
  constructor
  · refine all_append hA fun c hc => ?_
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · exact (hL c hc).2.2
  · refine all_append (fun c hc => (hR c hc).2.2) fun c hc => ?_
    rcases List.mem_cons.1 hc with rfl | hc
    · rfl
    · exact hB c hc

theorem xy {A A' B B' L L' R R' : Word ms} {s s' : S} (hL : ∀ c ∈ L, Pl c) (hL' : ∀ c ∈ L', Pl c)
    (hR : ∀ c ∈ R, Pl c) (hR' : ∀ c ∈ R', Pl c)
    (h : EqvGen (TS ms) (A ++ Lt.x :: L, s, R ++ Lt.y :: B) (A' ++ Lt.x :: L', s', R' ++ Lt.y :: B')) :
    A = A' ∧ B = B' ∧ EqvGen (TS ms) (L, s, R) (L', s', R') := by
  obtain ⟨h1, h2, h3⟩ := inv ms h
  dsimp only at h1 h2
  rw [gx_x ms (fun c hc => (hL c hc).1), gx_x ms (fun c hc => (hL' c hc).1)] at h1
  rw [gy_y ms (fun c hc => (hR c hc).2.1), gy_y ms (fun c hc => (hR' c hc).2.1)] at h2
  simp only [st, kx_x ms (fun c hc => (hL c hc).1), kx_x ms (fun c hc => (hL' c hc).1),
    ky_y ms (fun c hc => (hR c hc).2.1), ky_y ms (fun c hc => (hR' c hc).2.1)] at h3
  exact ⟨List.reverse_injective (List.cons.inj h1).2, (List.cons.inj h2).2, h3⟩

theorem good_sys (hrev : Rev ms) (U V : Word ms)
    (hU : IsPath lsrc ltgt false U true) (hV : IsPath lsrc ltgt false V true)
    (hU' : ∀ c ∈ U, c ≠ .x ∧ c ≠ .y ∧ ¬ (lsrc c = true ∧ ltgt c = false))
    (hV' : ∀ c ∈ V, c ≠ .x ∧ c ≠ .y ∧ ¬ (lsrc c = true ∧ ltgt c = false))
    (hUV : ¬ MEq (sys ms U V) U V) : Good (sys ms U V) lsrc ltgt := by
  obtain ⟨LU, sU, RU, eU, hLU, hRU⟩ := split_word ms hU hU'
  obtain ⟨LV, sV, RV, eV, hLV, hRV⟩ := split_word ms hV hV'
  have ex : ∀ A : Word ms, A ++ (sys ms U V).lam none :: (sys ms U V).p none =
      wd ms (A ++ Lt.x :: LV, sV, RV ++ Lt.y :: []) := by
    intro A
    simp [sys, wd, eV]
  have ey : ∀ B : Word ms, (sys ms U V).p' none ++ (sys ms U V).rho none :: B =
      wd ms ([] ++ Lt.x :: LU, sU, RU ++ Lt.y :: B) := by
    intro B
    simp [sys, wd, eU]
  have e1 : ∀ (k : Fin ms.length) (A : Word ms),
      A ++ (sys ms U V).lam (some k) :: (sys ms U V).p (some k) = _ := w1 ms
  have e2 : ∀ (k : Fin ms.length) (B : Word ms),
      (sys ms U V).p' (some k) ++ (sys ms U V).rho (some k) :: B = _ := w2 ms
  have dff : ∀ A : Word ms, IsPath lsrc ltgt false A false →
      (∀ c ∈ A, ¬ (lsrc c = true ∧ ltgt c = false)) → ∀ c ∈ A, isD c = false :=
    fun A h h' c hc => isD_ff (path_false h h' c hc)
  have dtt : ∀ A : Word ms, IsPath lsrc ltgt true A true →
      (∀ c ∈ A, ¬ (lsrc c = true ∧ ltgt c = false)) → ∀ c ∈ A, isD c = false :=
    fun A h h' c hc => isD_tt ((path_true h h').2 c hc)
  have dnil : ∀ c ∈ ([] : Word ms), isD c = false := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | k) <;> exact ⟨rfl, rfl⟩
  · rintro (_ | k) <;> exact ⟨rfl, rfl⟩
  · rintro (_ | k) <;> exact ⟨rfl, rfl⟩
  · rintro (_ | k) <;> exact ⟨rfl, rfl⟩
  · rintro (_ | k)
    · exact isPath_append hV ⟨rfl, rfl⟩
    · change IsPath lsrc ltgt false (pw ms k) true
      rw [pw_eq]
      exact (path_mk ms (all_append (ty_lams ms) (ty_hatA ms)) (ty_rhos ms)).1
  · rintro (_ | k)
    · exact ⟨rfl, hU⟩
    · change IsPath lsrc ltgt false (pw' ms k) true
      rw [pw'_eq]
      exact (path_mk ms (ty_lams ms) (all_append (ty_hatB ms) (ty_rhos ms))).1
  · rintro (_ | k)
    · refine all_append (fun c hc => (hV' c hc).2.2) fun c hc => ?_
      rw [List.mem_singleton.1 hc]
      simp [lsrc, ltgt]
    · change ∀ c ∈ pw ms k, _
      rw [pw_eq]
      exact (path_mk ms (all_append (ty_lams ms) (ty_hatA ms)) (ty_rhos ms)).2
  · rintro (_ | k)
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · simp [lsrc]
      · exact (hU' c hc).2.2
    · change ∀ c ∈ pw' ms k, _
      rw [pw'_eq]
      exact (path_mk ms (ty_lams ms) (all_append (ty_hatB ms) (ty_rhos ms))).2
  · rintro (_ | k) (_ | k') h <;> simp_all [sys]
  · rintro (_ | k) (_ | k') h <;> simp_all [sys]
  · rintro (_ | k) (_ | k') h <;> simp_all [sys]
  · rintro (_ | k) A A' hA hA' fA fA' h
    · rw [ex, ex, meq_iff ms U V (dt3 ms (dff A hA fA) dnil hLV hRV)
        (dt3 ms (dff A' hA' fA') dnil hLV hRV)] at h
      exact (xy ms hLV hLV hRV hRV h).1
    · rw [e1, e1, meq_iff ms U V (dt1 ms k (dff A hA fA)) (dt1 ms k (dff A' hA' fA'))] at h
      have h := graph_eq (out_unique hrev) (in_unique hrev) h (no_in hrev k A) (no_in hrev k A')
      exact Lk_inj ms (List.append_cancel_right (congrArg Prod.fst h))
  · rintro (_ | k) B B' hB hB' fB fB' h
    · rw [ey, ey, meq_iff ms U V (dt3 ms dnil (dtt B hB fB) hLU hRU)
        (dt3 ms dnil (dtt B' hB' fB') hLU hRU)] at h
      exact (xy ms hLU hLU hRU hRU h).2.1
    · rw [e2, e2, meq_iff ms U V (dt2 ms k (dtt B hB fB)) (dt2 ms k (dtt B' hB' fB'))] at h
      have h := graph_eq (out_unique hrev) (in_unique hrev) h (no_in' hrev k B) (no_in' hrev k B')
      exact Rk_inj ms (List.append_cancel_left (congrArg (fun T => T.2.2) h))
  · rintro (_ | k) (_ | k') A B hA hB fA fB h
    · rw [ey, ex, meq_iff ms U V (dt3 ms dnil (dtt B hB fB) hLU hRU)
        (dt3 ms (dff A hA fA) dnil hLV hRV)] at h
      refine hUV ?_
      have h := (xy ms hLU hLV hRU hRV h).2.2
      have := (meq_iff ms U V ⟨fun c hc => (hLU c hc).2.2, fun c hc => (hRU c hc).2.2⟩
        ⟨fun c hc => (hLV c hc).2.2, fun c hc => (hRV c hc).2.2⟩).2 h
      simp only [wd, ← eU, ← eV] at this
      exact this
    · rw [ey, e1, meq_iff ms U V (dt3 ms dnil (dtt B hB fB) hLU hRU)
        (dt1 ms k' (dff A hA fA))] at h
      have h := (inv ms h).2.1
      dsimp only at h
      rw [gy_y ms (fun c hc => (hRU c hc).2.1),
        gy_free ms (fun c hc => (pl_rhos ms c hc).2.1)] at h
      cases h
    · rw [e2, ex, meq_iff ms U V (dt2 ms k (dtt B hB fB))
        (dt3 ms (dff A hA fA) dnil hLV hRV)] at h
      have h := (inv ms h).1
      dsimp only at h
      rw [gx_x ms (fun c hc => (hLV c hc).1),
        gx_free ms (fun c hc => (pl_lams ms c hc).1)] at h
      cases h
    · rw [e2, e1, meq_iff ms U V (dt2 ms k (dtt B hB fB)) (dt1 ms k' (dff A hA fA))] at h
      have h := graph_eq (out_unique hrev) (in_unique hrev) h (no_in' hrev k B) (no_in hrev k' A)
      have h := congrArg (fun T => asL ms T.1) h
      dsimp only at h
      rw [asL_lams, asL_append, asL_hatA] at h
      exact (hrev.2.2 _ (List.get_mem ms k')).1 (List.append_eq_nil_iff.1 h.symm).1

end Main

end OMA.TB

namespace OMA.TE
open OMA.S_mo_286831 OMA.T OMA.H9 Relation

/-! ### reading fresh chain letters as words -/

theorem chain_extend {Y : Type} (E : List Y → List Y → Prop) (hE : ∀ w, E w w) (w : List ℕ) :
    ∀ (c k : ℕ) (f : ℕ → List Y), (∀ n, f n ≠ []) → c < k → (∀ b ∈ w, b < k) →
      E (w.flatMap f) (f c) → ∃ f' : ℕ → List Y, (∀ n < k, f' n = f n) ∧ (∀ n, f' n ≠ []) ∧
        ∀ r ∈ chainRules c w k, E (f' r.1 ++ f' r.2.1) (f' r.2.2) := by
  induction w with
  | nil =>
    intro c k f h1 _ _ _
    exact ⟨f, fun _ _ => rfl, h1, by simp [chainRules]⟩
  | cons a w ih =>
    intro c k f h1 hc hw h
    match w, ih, hw, h with
    | [], _, _, _ => exact ⟨f, fun _ _ => rfl, h1, by simp [chainRules]⟩
    | [b], _, _, h => exact ⟨f, fun _ _ => rfl, h1, by simpa [chainRules] using h⟩
    | b :: d :: w, ih, hw, h =>
      have hup : ∀ n < k, Function.update f k ((b :: d :: w).flatMap f) n = f n :=
        fun n hn => Function.update_of_ne hn.ne _ _
      have hw' : ∀ x ∈ b :: d :: w, x < k := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hcongr : (b :: d :: w).flatMap (Function.update f k ((b :: d :: w).flatMap f)) =
          (b :: d :: w).flatMap f := List.flatMap_congr fun x hx => hup x (hw' x hx)
      have hne : ∀ n, Function.update f k ((b :: d :: w).flatMap f) n ≠ [] := by
        intro n
        by_cases hn : n = k
        · subst hn
          rw [Function.update_self, List.flatMap_cons]
          exact fun h => h1 b (List.append_eq_nil_iff.1 h).1
        · rw [Function.update_of_ne hn]
          exact h1 n
      obtain ⟨f', g1, g2, g3⟩ := ih k (k + 1) _ hne (by omega)
        (fun x hx => (hw' x hx).trans (Nat.lt_succ_self k))
        (by rw [hcongr, Function.update_self]; exact hE _)
      refine ⟨f', fun n hn => (g1 n (by omega)).trans (hup n hn), g2, ?_⟩
      intro r hr
      simp only [chainRules, List.mem_cons] at hr
      rcases hr with rfl | hr
      · dsimp only
        have ha := hw a (by simp)
        rw [g1 a (by omega), hup a ha, g1 k (by omega), Function.update_self, g1 c (by omega),
          hup c hc]
        rwa [List.flatMap_cons] at h
      · exact g3 r (by simpa [chainRules] using hr)

/-- numbered rules of a list of definitions `c = w z` -/
theorem build {X : Type} (e : X → ℕ) (he : Function.Injective e) {B : ℕ} (hB : ∀ c, e c < B)
    (hB0 : 0 < B) (ds : List (X × List X × X))
    (h2 : ds.Pairwise fun d d' => d.1 ≠ d'.1 ∧ d.2.2 ≠ d'.2.2) :
    ∃ (n : ℕ) (R : List Rule), B ≤ n ∧ IsTreeLike n R ∧
      (∀ d ∈ ds, ∃ k, k + (d.2.1 ++ [d.2.2]).length ≤ n + 2 ∧
        chainRules (e d.1) ((d.2.1 ++ [d.2.2]).map e) k ⊆ R) ∧
      (∀ r ∈ R, (B ≤ r.2.2 ∨ ∃ d ∈ ds, r.2.2 = e d.1) ∧ (B ≤ r.2.1 ∨ ∃ d ∈ ds, r.2.1 = e d.2.2)) ∧
      ∀ (Y : Type) (E : List Y → List Y → Prop) (f : ℕ → List Y), (∀ w, E w w) → (∀ n, f n ≠ []) →
        (∀ d ∈ ds, E (((d.2.1 ++ [d.2.2]).map e).flatMap f) (f (e d.1))) →
        ∃ f' : ℕ → List Y, (∀ m < B, f' m = f m) ∧ (∀ m, f' m ≠ []) ∧
          ∀ r ∈ R, E (f' r.1 ++ f' r.2.1) (f' r.2.2) := by
  induction ds with
  | nil =>
    exact ⟨B, [], le_rfl, ⟨hB0, by simp, by simp⟩, by simp, by simp,
      fun Y E f _ h _ => ⟨f, fun _ _ => rfl, h, by simp⟩⟩
  | cons d ds ih =>
    rw [List.pairwise_cons] at h2
    obtain ⟨n, R, hn, hT, hc, hr, hs⟩ := ih h2.2
    have hwB : ∀ b ∈ (d.2.1 ++ [d.2.2]).map e, b < B := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb
      exact hB c
    have hwn : ∀ b ∈ (d.2.1 ++ [d.2.2]).map e, b < n := fun b hb => (hwB b hb).trans_le hn
    have hcn : e d.1 < n := (hB _).trans_le hn
    refine ⟨n + ((d.2.1 ++ [d.2.2]).map e).length,
      R ++ chainRules (e d.1) ((d.2.1 ++ [d.2.2]).map e) n, by omega,
      isTreeLike_append_chain _ R (e d.1) n _ hT hcn hwn ?_ ?_ (by omega) (by omega), ?_, ?_, ?_⟩
    · intro r hr'
      rcases (hr r hr').1 with h | ⟨d', hd', h⟩
      · have := hB d.1
        omega
      · rw [h]
        exact fun h' => (h2.1 d' hd').1 (he h').symm
    · intro r hr' hs'
      have hl : r.2.1 = e d.2.2 :=
        suffix_last (l := d.2.1.map e) (d := e d.2.2) (by simpa using hs')
      rcases (hr r hr').2 with h | ⟨d', hd', h⟩
      · have := hB d.2.2
        omega
      · exact (h2.1 d' hd').2 (he (hl.symm.trans h))
    · intro d' hd'
      rcases List.mem_cons.1 hd' with rfl | hd'
      · exact ⟨n, by rw [List.length_map]; omega, List.subset_append_right _ _⟩
      · obtain ⟨k, h1, h3⟩ := hc d' hd'
        exact ⟨k, by omega, fun x hx => List.mem_append_left _ (h3 hx)⟩
    · intro r hr'
      rcases List.mem_append.1 hr' with hr' | hr'
      · obtain ⟨h1, h3⟩ := hr r hr'
        constructor
        · rcases h1 with h | ⟨d', hd', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h⟩
        · rcases h3 with h | ⟨d', hd', h⟩
          · exact Or.inl h
          · exact Or.inr ⟨d', List.mem_cons_of_mem _ hd', h⟩
      · obtain ⟨h1, h3⟩ := mem_chainRules _ _ _ _ hr'
        constructor
        · rcases h1 with h | h
          · exact Or.inr ⟨d, by simp, h⟩
          · exact Or.inl (hn.trans h)
        · rcases h3 with h | h
          · exact Or.inl (hn.trans h)
          · exact Or.inr ⟨d, by simp,
              suffix_last (l := d.2.1.map e) (d := e d.2.2) (by simpa using h)⟩
    · intro Y E f hE hf hd
      obtain ⟨f1, g1, g2, g3⟩ := hs Y E f hE hf fun d' hd' => hd d' (List.mem_cons_of_mem _ hd')
      have hfl : ((d.2.1 ++ [d.2.2]).map e).flatMap f1 = ((d.2.1 ++ [d.2.2]).map e).flatMap f :=
        List.flatMap_congr fun x hx => g1 x (hwB x hx)
      obtain ⟨f2, k1, k2, k3⟩ := chain_extend E hE ((d.2.1 ++ [d.2.2]).map e) (e d.1) n f1 g2 hcn hwn
        (by rw [hfl, g1 _ (hB _)]; exact hd d (by simp))
      refine ⟨f2, fun m hm => (k1 m (by omega)).trans (g1 m hm), k2, ?_⟩
      intro r hr'
      rcases List.mem_append.1 hr' with hr' | hr'
      · obtain ⟨b1, b2, b3⟩ := hT.2.1 r hr'
        rw [k1 _ b1, k1 _ b2, k1 _ b3]
        exact g3 r hr'
      · exact k3 r hr'

/-! ### congruence in context -/

theorem ex_word {α : Type} {l : List α} (h : l ≠ []) : ∃ x : FreeSemigroup α, word x = l := by
  cases l with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨⟨a, t⟩, rfl⟩

theorem conGen_ctx {n : ℕ} {R : List Rule} {u v : FreeSemigroup (Fin n)}
    (h : conGen (relation R) u v) (p q : List (Fin n)) {x y : FreeSemigroup (Fin n)}
    (hx : word x = p ++ word u ++ q) (hy : word y = p ++ word v ++ q) :
    conGen (relation R) x y := by
  have h1 : ∃ u1 v1, word u1 = word u ++ q ∧ word v1 = word v ++ q ∧
      conGen (relation R) u1 v1 := by
    cases q with
    | nil => exact ⟨u, v, by simp, by simp, h⟩
    | cons d q => exact ⟨u * ⟨d, q⟩, v * ⟨d, q⟩, rfl, rfl,
        (conGen (relation R)).mul h ((conGen (relation R)).refl _)⟩
  obtain ⟨u1, v1, e1, e2, h1⟩ := h1
  rw [List.append_assoc, ← e1] at hx
  rw [List.append_assoc, ← e2] at hy
  cases p with
  | nil =>
    obtain rfl : x = u1 := word_injective hx
    obtain rfl : y = v1 := word_injective hy
    exact h1
  | cons d p =>
    obtain rfl : x = ⟨d, p⟩ * u1 := word_injective hx
    obtain rfl : y = ⟨d, p⟩ * v1 := word_injective hy
    exact (conGen (relation R)).mul ((conGen (relation R)).refl _) h1

section Main
variable {J I S : Type} (ms : List (Move J I S))

theorem core {n : ℕ} {R : List Rule} {a b c p p' : FreeSemigroup (Fin n)}
    (h1 : conGen (relation R) a (a * p * c)) (h2 : conGen (relation R) b (c * p' * b)) :
    conGen (relation R) (a * p * b) (a * p' * b) := by
  have h3 : conGen (relation R) (a * p * b) (a * p * (c * p' * b)) :=
    (conGen (relation R)).mul ((conGen (relation R)).refl _) h2
  have h4 : conGen (relation R) (a * p' * b) (a * p * c * p' * b) :=
    (conGen (relation R)).mul ((conGen (relation R)).mul h1 ((conGen (relation R)).refl _))
      ((conGen (relation R)).refl _)
  have e : a * p * (c * p' * b) = a * p * c * p' * b := by simp only [mul_assoc]
  rw [e] at h3
  exact (conGen (relation R)).trans h3 ((conGen (relation R)).symm h4)

theorem pos_aux {n : ℕ} {R : List Rule} (f : Lt J I S ms.length → Fin n)
    (hlam : ∀ (k : Fin ms.length) (z : FreeSemigroup (Fin n)),
      word z = (Lt.lam k :: pw ms k ++ [Lt.u k]).map f →
      conGen (relation R) (FreeSemigroup.of (f (Lt.lam k))) z)
    (hrho : ∀ (k : Fin ms.length) (z : FreeSemigroup (Fin n)),
      word z = (Lt.u k :: pw' ms k ++ [Lt.rho k]).map f →
      conGen (relation R) (FreeSemigroup.of (f (Lt.rho k))) z)
    {U V w w' : Word ms} (h : MEq (sys ms U V) w w') : (w = [] ↔ w' = []) ∧
      ∀ z z' : FreeSemigroup (Fin n), word z = w.map f → word z' = w'.map f →
        conGen (relation R) z z' := by
  induction h with
  | rel w w' h =>
    obtain ⟨k, A, B⟩ := h
    refine ⟨by simp, ?_⟩
    intro z z' hz hz'
    obtain ⟨p, hp⟩ := ex_word (l := (pw ms k).map f) (by simp [pw])
    obtain ⟨p', hp'⟩ := ex_word (l := (pw' ms k).map f) (by simp [pw'])
    have h1 := hlam k (FreeSemigroup.of (f (Lt.lam k)) * p * FreeSemigroup.of (f (Lt.u k)))
      (by rw [word_mul, word_mul, hp]; simp [word])
    have h2 := hrho k (FreeSemigroup.of (f (Lt.u k)) * p' * FreeSemigroup.of (f (Lt.rho k)))
      (by rw [word_mul, word_mul, hp']; simp [word])
    refine conGen_ctx (core h1 h2) (A.map f) (B.map f) ?_ ?_
    · rw [hz, word_mul, word_mul, hp]
      simp [word, sys]
    · rw [hz', word_mul, word_mul, hp']
      simp [word, sys]
  | refl w =>
    refine ⟨Iff.rfl, fun z z' hz hz' => ?_⟩
    rw [word_injective (hz.trans hz'.symm)]
    exact (conGen (relation R)).refl _
  | symm w w' _ ih =>
    exact ⟨ih.1.symm, fun z z' hz hz' => (conGen (relation R)).symm (ih.2 z' z hz' hz)⟩
  | trans w1 w2 w3 _ _ ih1 ih2 =>
    refine ⟨ih1.1.trans ih2.1, fun z z' hz hz' => ?_⟩
    have hne : w2 ≠ [] := by
      intro h
      rw [ih1.1.2 h] at hz
      simp [word] at hz
    obtain ⟨z2, hz2⟩ := ex_word (l := w2.map f) (by simpa using hne)
    exact (conGen (relation R)).trans (ih1.2 z z2 hz hz2) (ih2.2 z2 z' hz2 hz')

/-! ### the negative direction -/

theorem sim_ctx {X K : Type} {Q : Sys X K} {a b : List X} (h : Sim Q a b) (p q : List X) :
    Sim Q (p ++ a ++ q) (p ++ b ++ q) := by
  induction h with
  | rel a b h =>
    refine .rel _ _ ?_
    cases h with
    | l k A B =>
      have := DStep.l (Q := Q) k (p ++ A) (B ++ q)
      simp only [List.append_assoc, List.cons_append] at this ⊢
      exact this
    | r k A B =>
      have := DStep.r (Q := Q) k (p ++ A) (B ++ q)
      simp only [List.append_assoc, List.cons_append] at this ⊢
      exact this
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem sim_append {X K : Type} {Q : Sys X K} {a b a' b' : List X} (h : Sim Q a b)
    (h' : Sim Q a' b') : Sim Q (a ++ a') (b ++ b') := by
  have h1 := sim_ctx h [] a'
  have h2 := sim_ctx h' b []
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact .trans _ _ _ h1 h2

theorem neg_aux {X K : Type} {Q : Sys X K} {n : ℕ} {R : List Rule} (f : ℕ → List X)
    (hf : ∀ r ∈ R, Sim Q (f r.1 ++ f r.2.1) (f r.2.2)) {z z' : FreeSemigroup (Fin n)}
    (h : conGen (relation R) z z') :
    Sim Q ((word z).flatMap fun i => f i.val) ((word z').flatMap fun i => f i.val) := by
  have h' : ConGen.Rel (relation R) z z' := h
  clear h
  induction h' with
  | of x y h =>
    obtain ⟨a, b, c, hr, rfl, rfl⟩ := h
    simpa [word] using hf _ hr
  | refl x => exact .refl _
  | symm _ ih => exact .symm _ _ ih
  | trans _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  | mul _ _ ih1 ih2 =>
    rw [word_mul, word_mul, List.flatMap_append, List.flatMap_append]
    exact sim_append ih1 ih2

theorem map_flat {X : Type} {e : X → ℕ} {f : ℕ → List X} (h : ∀ c, f (e c) = [c]) (w : List X) :
    (w.map e).flatMap f = w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.map_cons, List.flatMap_cons, ih, h]; rfl

theorem snd_congr {X : Type} {E : List X → List X → Prop} {f f' : ℕ → List X} {R : List Rule}
    {n : ℕ} (hR : ∀ r ∈ R, r.1 < n ∧ r.2.1 < n ∧ r.2.2 < n) (h : ∀ m < n, f' m = f m)
    (hf : ∀ r ∈ R, E (f r.1 ++ f r.2.1) (f r.2.2)) :
    ∀ r ∈ R, E (f' r.1 ++ f' r.2.1) (f' r.2.2) := by
  intro r hr
  obtain ⟨b1, b2, b3⟩ := hR r hr
  rw [h _ b1, h _ b2, h _ b3]
  exact hf r hr

/-- the gadget letters read as x, y, s, t -/
def gad (n : ℕ) (f : ℕ → Word ms) (m : ℕ) : Word ms :=
  if m = n then [.x] else if m = n + 1 then [.y] else if m = n + 2 then [.s]
  else if m = n + 3 then [.t] else f m

theorem neg_gadget {n0 : ℕ} {R0 : List Rule} (hT : IsTreeLike n0 R0) {e : Lt J I S ms.length → ℕ}
    (he : ∀ c, e c < n0) (U V : Word ms) (f : ℕ → Word ms) (hf : ∀ m, f m ≠ [])
    (hfe : ∀ c, f (e c) = [c]) (hR : ∀ r ∈ R0, Sim (sys ms U V) (f r.1 ++ f r.2.1) (f r.2.2)) :
    ∃ f' : ℕ → Word ms, (∀ m, f' m ≠ []) ∧
      ∀ r ∈ R0 ++ gadgetRules n0 (U.map e) (V.map e),
        Sim (sys ms U V) (f' r.1 ++ f' r.2.1) (f' r.2.2) := by
  have hE : ∀ w, Sim (sys ms U V) w w := fun w => .refl w
  have g0 : ∀ m < n0, gad ms n0 f m = f m := by
    intro m hm
    rw [gad, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have gne : ∀ m, gad ms n0 f m ≠ [] := by
    intro m
    unfold gad
    split_ifs <;> first | exact hf m | simp
  have gx : gad ms n0 f n0 = [.x] := by simp [gad]
  have gy : gad ms n0 f (n0 + 1) = [.y] := by simp [gad]
  have gs : gad ms n0 f (n0 + 2) = [.s] := by simp [gad]
  have gt : gad ms n0 f (n0 + 3) = [.t] := by simp [gad]
  have ge : ∀ c, gad ms n0 f (e c) = [c] := fun c => (g0 _ (he c)).trans (hfe c)
  have hle : ∀ W : Word ms, ∀ b ∈ W.map e, b < n0 := by
    intro W b hb
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hb
    exact he c
  have hb1 : ∀ b ∈ n0 :: (V.map e ++ [n0 + 1, n0 + 3]), b < n0 + 4 := by
    intro b hb
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb | hb
    · omega
    · have := hle V b hb
      omega
    · omega
    · omega
  have hb2 : ∀ b ∈ (n0 + 2) :: n0 :: (U.map e ++ [n0 + 1]), b < n0 + 4 := by
    intro b hb
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb | hb
    · omega
    · omega
    · have := hle U b hb
      omega
    · omega
  have sx : Sim (sys ms U V) (.x :: (V ++ [.y, .t])) [.x] := by
    have := DStep.l (Q := sys ms U V) none [] []
    refine .rel _ _ ?_
    simpa [sys] using this
  have sy : Sim (sys ms U V) (.s :: .x :: (U ++ [.y])) [.y] := by
    have := DStep.r (Q := sys ms U V) none [] []
    refine .rel _ _ ?_
    simpa [sys] using this
  obtain ⟨f1, a1, a2, a3⟩ := chain_extend (Sim (sys ms U V)) hE
    (n0 :: (V.map e ++ [n0 + 1, n0 + 3])) n0 (n0 + 4) (gad ms n0 f) gne (by omega) hb1 (by
      rw [List.flatMap_cons, List.flatMap_append, map_flat ge, gx]
      simpa [gy, gt] using sx)
  have a1e : ∀ c, f1 (e c) = [c] := fun c => (a1 _ (by have := he c; omega)).trans (ge c)
  obtain ⟨f2, c1, c2, c3⟩ := chain_extend (Sim (sys ms U V)) hE
    ((n0 + 2) :: n0 :: (U.map e ++ [n0 + 1])) (n0 + 1) (n0 + (V.map e).length + 5) f1 a2 (by omega)
    (fun b hb => (hb2 b hb).trans_le (by omega)) (by
      rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, map_flat a1e,
        a1 _ (by omega), a1 _ (by omega), a1 _ (by omega), gs, gx, gy]
      simpa [a1 (n0 + 1) (by omega), gy] using sy)
  refine ⟨f2, c2, ?_⟩
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · refine snd_congr hT.2.1 (fun m hm => ?_) hR r hr
    rw [c1 m (by omega), a1 m (by omega), g0 m hm]
  · rcases List.mem_append.1 hr with hr | hr
    · have ht : IsTreeLike (n0 + (V.map e).length + 5)
          (chainRules n0 (n0 :: (V.map e ++ [n0 + 1, n0 + 3])) (n0 + 4)) :=
        isTreeLike_chain (by omega) hb1 (by omega) (by simp; omega)
      exact snd_congr ht.2.1 c1 a3 r hr
    · exact c3 r hr

/-! ### the encoding -/

theorem finite_Lt [Fintype J] [Fintype I] [Fintype S] (N : ℕ) : Finite (Lt J I S N) := by
  let g : Lt J I S N → J ⊕ I ⊕ S ⊕ Fin N ⊕ Fin N ⊕ Fin N ⊕ Fin 4 := fun c => match c with
    | .a j => .inl j
    | .b i => .inr (.inl i)
    | .d s => .inr (.inr (.inl s))
    | .lam k => .inr (.inr (.inr (.inl k)))
    | .rho k => .inr (.inr (.inr (.inr (.inl k))))
    | .u k => .inr (.inr (.inr (.inr (.inr (.inl k)))))
    | .x => .inr (.inr (.inr (.inr (.inr (.inr 0)))))
    | .y => .inr (.inr (.inr (.inr (.inr (.inr 1)))))
    | .s => .inr (.inr (.inr (.inr (.inr (.inr 2)))))
    | .t => .inr (.inr (.inr (.inr (.inr (.inr 3)))))
  refine Finite.of_injective g ?_
  intro a b h
  cases a <;> cases b <;> simp_all [g]

/-- the defining equations `c = w z` of the machine letters -/
def dfs : List (Lt J I S ms.length × Word ms × Lt J I S ms.length) :=
  (List.finRange ms.length).map (fun k => (Lt.lam k, Lt.lam k :: pw ms k, Lt.u k)) ++
    (List.finRange ms.length).map (fun k => (Lt.rho k, Lt.u k :: pw' ms k, Lt.rho k))

theorem dfs_pairwise : (dfs ms).Pairwise fun d d' => d.1 ≠ d'.1 ∧ d.2.2 ≠ d'.2.2 := by
  rw [dfs, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨(List.nodup_finRange _).imp ?_, (List.nodup_finRange _).imp ?_, ?_⟩
  · intro a b h
    simpa using h
  · intro a b h
    simpa using h
  · intro a ha b hb
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 ha
    obtain ⟨k', _, rfl⟩ := List.mem_map.1 hb
    simp

theorem encode {J I S : Type} [Fintype J] [Fintype I] [Fintype S] (ms : List (Move J I S)) :
    ∃ (n0 : ℕ) (R0 : List Rule) (enc : Lt J I S ms.length → ℕ), IsTreeLike n0 R0 ∧
      (∀ c, c ≠ .x → c ≠ .y → c ≠ .s → c ≠ .t → enc c < n0) ∧
      (∀ U V : Word ms, U ≠ [] → V ≠ [] → (∀ c ∈ U ++ V, c ≠ .x ∧ c ≠ .y ∧ c ≠ .s ∧ c ≠ .t) →
        (MEq (sys ms U V) U V → HasIdempotent (n0 + V.length + U.length + 6)
          (R0 ++ gadgetRules n0 (U.map enc) (V.map enc))) ∧
        (HasIdempotent (n0 + V.length + U.length + 6)
            (R0 ++ gadgetRules n0 (U.map enc) (V.map enc)) →
          ∃ e : Word ms, e ≠ [] ∧ Sim (sys ms U V) (e ++ e) e)) := by
  classical
  have := finite_Lt (J := J) (I := I) (S := S) ms.length
  obtain ⟨M, ⟨eq⟩⟩ := Finite.exists_equiv_fin (Lt J I S ms.length)
  have hinj : Function.Injective fun c => (eq c).val := fun a b h => eq.injective (Fin.ext h)
  obtain ⟨n0, R0, hB, hT, hc, -, hs⟩ := build (fun c => (eq c).val) hinj (B := M + 1)
    (fun c => (eq c).isLt.trans (Nat.lt_succ_self M)) (Nat.succ_pos M) (dfs ms) (dfs_pairwise ms)
  have hlt : ∀ c, (eq c).val < n0 := fun c => by have := (eq c).isLt; omega
  refine ⟨n0, R0, fun c => (eq c).val, hT, fun c _ _ _ _ => hlt c, ?_⟩
  intro U V hU hV _
  constructor
  · intro h
    let f : Lt J I S ms.length → Fin n0 := fun c => ⟨(eq c).val, hlt c⟩
    have key : ∀ d ∈ dfs ms, d.2.1 ≠ [] → ∀ z : FreeSemigroup (Fin n0),
        word z = (d.2.1 ++ [d.2.2]).map f →
        conGen (relation R0) (FreeSemigroup.of (f d.1)) z := by
      intro d hd hne z hz
      obtain ⟨k, h1, h2⟩ := hc d hd
      refine chain_conGen (k := k) ?_ ?_ ?_
      · rw [hz, List.length_map, List.length_append]
        have := List.length_pos_iff.2 hne
        simp only [List.length_cons, List.length_nil]
        omega
      · rw [hz, List.length_map]
        exact h1
      · rw [hz, List.map_map]
        exact h2
    have hp := (pos_aux ms (R := R0) f
      (fun k z hz => key (Lt.lam k, Lt.lam k :: pw ms k, Lt.u k)
        (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange k))) (by simp) z hz)
      (fun k z hz => key (Lt.rho k, Lt.u k :: pw' ms k, Lt.rho k)
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange k))) (by simp) z hz) h).2
    obtain ⟨u, hu⟩ := ex_word (l := U.map f) (by simpa using hU)
    obtain ⟨v, hv⟩ := ex_word (l := V.map f) (by simpa using hV)
    have hi := hasIdempotent_gadget (hp u v hu hv)
    rw [hu, hv, List.length_map, List.length_map, List.map_map, List.map_map] at hi
    exact hi
  · rintro ⟨z, hz⟩
    let f0 : ℕ → Word ms := fun m => if h : ∃ c, (eq c).val = m then [h.choose] else [.x]
    have hf0 : ∀ m, f0 m ≠ [] := by
      intro m
      by_cases h : ∃ c, (eq c).val = m
      · simp [f0, h]
      · simp [f0, h]
    have hfe : ∀ c, f0 (eq c).val = [c] := by
      intro c
      have h : ∃ c', (eq c').val = (eq c).val := ⟨c, rfl⟩
      have h' : h.choose = c := hinj h.choose_spec
      simp only [f0]
      rw [dif_pos h, h']
    obtain ⟨f1, a1, a2, a3⟩ := hs _ (Sim (sys ms U V)) f0 (fun w => .refl w) hf0 (by
      intro d hd
      rw [map_flat hfe, hfe]
      rcases List.mem_append.1 hd with hd | hd
      · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hd
        have := DStep.l (Q := sys ms U V) (some k) [] []
        exact .rel _ _ this
      · obtain ⟨k, _, rfl⟩ := List.mem_map.1 hd
        have := DStep.r (Q := sys ms U V) (some k) [] []
        exact .rel _ _ this)
    obtain ⟨f2, b1, b2⟩ := neg_gadget ms hT hlt U V f1 a2
      (fun c => (a1 _ ((eq c).isLt.trans (Nat.lt_succ_self M))).trans (hfe c)) a3
    refine ⟨(word z).flatMap fun i => f2 i.val, ?_, ?_⟩
    · rw [word, List.flatMap_cons]
      exact fun h => b1 _ (List.append_eq_nil_iff.1 h).1
    · have := neg_aux f2 b2 hz
      rwa [word_mul, List.flatMap_append] at this

end Main

end OMA.TE

namespace OMA.TC
open OMA.T Relation

/-- stack symbols: tape letters, history letters, the bottom marker -/
inductive Sy (Γ Q : Type)
  | g (x : Γ) | h (q : Q) (d b : Bool) (x : Γ) | e

/-- states of the one-copy machine -/
inductive St1 (Γ Q : Type)
  | st (b d : Bool) (q : Q) | ex (d : Bool) (q : Q) | tu (d : Bool) (q : Q) (b : Bool) (x : Γ)

/-- states of the doubled machine -/
inductive Sd (Γ Q : Type)
  | f (s : St1 Γ Q) | b (s : St1 Γ Q) | br (d : Bool) (q : Q) (b : Bool) (x : Γ)

/-- the move from state `s` reading `β` ahead in direction `d` to state `t` pushing `α` behind -/
def mkm {X S : Type} (d : Bool) (s : S) (β α : List X) (t : S) : Move X X S :=
  match d with
  | true => ⟨s, β, α, t, true⟩
  | false => ⟨t, α, β, s, false⟩

/-- the configuration with stack `a` behind and `b` ahead, seen in direction `d` -/
def cf {X S : Type} (d : Bool) (a : List X) (s : S) (b : List X) : Cfg X X S :=
  match d with
  | true => (a, s, b)
  | false => (b, s, a)

/-- moves of the one-copy machine with their ranks -/
inductive F {Γ Q : Type} [Inhabited Γ] (δ : Q → Γ → Option (Q × Γ × Bool)) :
    ℕ → Bool → St1 Γ Q → List (Sy Γ Q) → List (Sy Γ Q) → St1 Γ Q → Prop
  | skip (d : Bool) (q q1 : Q) (d1 b1 : Bool) (x1 : Γ) :
      F δ 0 d (.st false d q) [.h q1 d1 b1 x1] [.h q1 d1 b1 x1] (.st false d q)
  | fin (d : Bool) (q : Q) : F δ 0 d (.st false d q) [.e] [.e] (.ex d q)
  | ext (d : Bool) (q : Q) : F δ 1 (!d) (.ex d q) [.e] [.g default, .e] (.st true d q)
  | go (d b : Bool) (q : Q) (x : Γ) (q' : Q) (x' : Γ) (hd : δ q x = some (q', x', d)) :
      F δ 2 d (.st b d q) [.g x] [.g x', .h q d b x] (.st false d q')
  | trn (d b : Bool) (q : Q) (x : Γ) (q' : Q) (x' : Γ) (hd : δ q x = some (q', x', !d)) :
      F δ 2 d (.st b d q) [.g x] [.e] (.tu d q b x)
  | bak (d b : Bool) (q : Q) (x : Γ) (q' : Q) (x' : Γ) (hd : δ q x = some (q', x', !d)) :
      F δ 3 (!d) (.tu d q b x) [.e] [.g x', .h q d b x] (.st false (!d) q')

/-- moves of the doubled machine with their ranks -/
inductive A {Γ Q : Type} [Inhabited Γ] (δ : Q → Γ → Option (Q × Γ × Bool)) :
    ℕ → Bool → Sd Γ Q → List (Sy Γ Q) → List (Sy Γ Q) → Sd Γ Q → Prop
  | f (r : ℕ) (d : Bool) (s : St1 Γ Q) (β α : List (Sy Γ Q)) (t : St1 Γ Q) (hF : F δ r d s β α t) :
      A δ r d (.f s) β α (.f t)
  | b (r : ℕ) (d : Bool) (s : St1 Γ Q) (β α : List (Sy Γ Q)) (t : St1 Γ Q) (hF : F δ r d s β α t) :
      A δ (10 - r) (!d) (.b t) α β (.b s)
  | br1 (d b : Bool) (q : Q) (x : Γ) (hd : δ q x = none) :
      A δ 5 d (.f (.st b d q)) [.g x] [.e] (.br d q b x)
  | br2 (d b : Bool) (q : Q) (x : Γ) (hd : δ q x = none) :
      A δ 6 (!d) (.br d q b x) [.e] [.g x] (.b (.st b d q))

section Combinatorics
variable {Γ Q : Type} [Inhabited Γ] {δ : Q → Γ → Option (Q × Γ × Bool)}

theorem F_rank {r d s β α t} (h : F δ r d s β α t) : r ≤ 3 := by
  cases h <;> omega

theorem F_len {r d s β α t} (h : F δ r d s β α t) :
    (β ≠ [] ∧ α ≠ []) ∧ β.length ≤ 2 ∧ α.length ≤ 2 := by
  cases h <;> simp

theorem A_len {r d s β α t} (h : A δ r d s β α t) :
    (β ≠ [] ∧ α ≠ []) ∧ β.length ≤ 2 ∧ α.length ≤ 2 := by
  cases h with
  | f _ _ _ _ _ _ h => exact F_len h
  | b _ _ _ _ _ _ h => exact ⟨⟨(F_len h).1.2, (F_len h).1.1⟩, (F_len h).2.2, (F_len h).2.1⟩
  | br1 => simp
  | br2 => simp

theorem A_rank {r d s β α t} (h : A δ r d s β α t) : r < 11 := by
  cases h with
  | f _ _ _ _ _ _ h => have := F_rank h; omega
  | b _ _ _ _ _ _ h => omega
  | br1 => omega
  | br2 => omega

theorem F_in {r d s β α t r' d' s' β' α' t'} (h : F δ r d s β α t) (h' : F δ r' d' s' β' α' t')
    (ht : t = t') (hc : Cmp α α') : r = r' ∧ d = d' ∧ s = s' ∧ β = β' ∧ α = α' := by
  cases h <;> cases h' <;> simp [Cmp] at ht hc ⊢ <;> (try rcases hc with hc | hc) <;> grind

theorem F_out {r d s β α t r' d' s' β' α' t'} (h : F δ r d s β α t) (h' : F δ r' d' s' β' α' t')
    (hs : s = s') (hc : Cmp β β') : r = r' ∧ d = d' ∧ t = t' ∧ β = β' ∧ α = α' := by
  cases h <;> cases h' <;> simp [Cmp] at hs hc ⊢ <;> (try rcases hc with hc | hc) <;> simp_all

theorem F_io {r d s β α t r' d' s' β' α' t'} (h : F δ r d s β α t) (h' : F δ r' d' s' β' α' t')
    (hd : d ≠ d') (hs : s = t') (hc : Cmp β α') : r' < r := by
  cases h <;> cases h' <;> simp [Cmp] at hs hc hd ⊢ <;> (try rcases hc with hc | hc) <;> simp_all

theorem F_no {r d s β α t b d' q x} (h : F δ r d s β α t) (hs : s = .st b d' q)
    (hc : Cmp β [.g x]) : δ q x ≠ none := by
  cases h <;> simp [Cmp] at hs hc ⊢ <;> (try rcases hc with hc | hc) <;> simp_all

theorem Cmp_symm {X : Type} {v w : List X} (h : Cmp v w) : Cmp w v := Or.symm h

theorem A_in {r d s β α t r' d' s' β' α' t'} (h : A δ r d s β α t) (h' : A δ r' d' s' β' α' t')
    (ht : t = t') (hc : Cmp α α') : r = r' ∧ d = d' ∧ s = s' ∧ β = β' ∧ α = α' := by
  cases h with
  | f _ _ _ _ _ _ h =>
    cases h' with
    | f _ _ _ _ _ _ h' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := F_in h h' (by simpa using ht) hc
      simp [h1, h2, h3, h4, h5]
    | _ => simp at ht
  | b _ _ _ _ _ _ h =>
    cases h' with
    | b _ _ _ _ _ _ h' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := F_out h h' (by simpa using ht) hc
      simp [h1, h2, h3, h4, h5]
    | br2 d b q x hd => exact absurd hd (F_no h (by simpa using ht) hc)
    | _ => simp at ht
  | br1 =>
    cases h' with
    | br1 => simp at ht ⊢; simp_all
    | _ => simp at ht
  | br2 d b q x hd =>
    cases h' with
    | br2 => simp [Cmp] at ht hc ⊢; rcases hc with hc | hc <;> simp_all
    | b _ _ _ _ _ _ h' => exact absurd hd (F_no h' (by simpa using ht.symm) (Cmp_symm hc))
    | _ => simp at ht

theorem A_out {r d s β α t r' d' s' β' α' t'} (h : A δ r d s β α t) (h' : A δ r' d' s' β' α' t')
    (hs : s = s') (hc : Cmp β β') : r = r' ∧ d = d' ∧ t = t' ∧ β = β' ∧ α = α' := by
  cases h with
  | f _ _ _ _ _ _ h =>
    cases h' with
    | f _ _ _ _ _ _ h' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := F_out h h' (by simpa using hs) hc
      simp [h1, h2, h3, h4, h5]
    | br1 d b q x hd => exact absurd hd (F_no h (by simpa using hs) hc)
    | _ => simp at hs
  | b _ _ _ _ _ _ h =>
    cases h' with
    | b _ _ _ _ _ _ h' =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := F_in h h' (by simpa using hs) hc
      simp [h1, h2, h3, h4, h5]
    | _ => simp at hs
  | br1 d b q x hd =>
    cases h' with
    | br1 => simp [Cmp] at hs hc ⊢; rcases hc with hc | hc <;> simp_all
    | f _ _ _ _ _ _ h' => exact absurd hd (F_no h' (by simpa using hs.symm) (Cmp_symm hc))
    | _ => simp at hs
  | br2 d b q x hd =>
    cases h' with
    | br2 => simp at hs ⊢; simp_all
    | _ => simp at hs

theorem A_io {r d s β α t r' d' s' β' α' t'} (h : A δ r d s β α t) (h' : A δ r' d' s' β' α' t')
    (hd : d ≠ d') (hs : s = t') (hc : Cmp β α') : r' < r := by
  cases h with
  | f _ _ _ _ _ _ h =>
    cases h' with
    | f _ _ _ _ _ _ h' => exact F_io h h' hd (by simpa using hs) hc
    | _ => simp at hs
  | b _ _ _ _ _ _ h =>
    cases h' with
    | b _ _ _ _ _ _ h' =>
      have := F_io h' h (by simpa using hd.symm) (by simpa using hs.symm) (Cmp_symm hc)
      have := F_rank h'
      omega
    | br2 => have := F_rank h; omega
    | _ => simp at hs
  | br1 =>
    cases h' with
    | f _ _ _ _ _ _ h' => have := F_rank h'; omega
    | _ => simp at hs
  | br2 =>
    cases h' with
    | br1 => omega
    | _ => simp at hs

/-- the direction in which a state is left -/
def o1 : St1 Γ Q → Bool
  | .st _ d _ => d
  | .ex d _ => !d
  | .tu d _ _ _ => !d
/-- the direction in which a state is entered -/
def i1 : St1 Γ Q → Bool
  | .st b d _ => cond b (!d) d
  | .ex d _ => d
  | .tu d _ _ _ => d
def o2 : Sd Γ Q → Bool
  | .f s => o1 s
  | .b s => !(i1 s)
  | .br d _ _ _ => !d
def i2 : Sd Γ Q → Bool
  | .f s => i1 s
  | .b s => !(o1 s)
  | .br d _ _ _ => d

theorem F_dir {r d s β α t} (h : F δ r d s β α t) : o1 s = d ∧ i1 t = d := by
  cases h <;> simp [o1, i1]

theorem A_dir {r d s β α t} (h : A δ r d s β α t) : o2 s = d ∧ i2 t = d := by
  cases h with
  | f _ _ _ _ _ _ h => exact F_dir h
  | b _ _ _ _ _ _ h => simp [o2, i2, F_dir h]
  | br1 => simp [o2, i2, o1]
  | br2 => simp [o2, i2, o1]

theorem compat_mkm {X S : Type} {d d' : Bool} {s t s' t' : S} {β α β' α' : List X}
    (h1 : d = d' → (t = t' → ¬ Cmp α α') ∧ (s = s' → ¬ Cmp β β'))
    (h2 : d ≠ d' → s = t' → ¬ Cmp β α') : Compat (mkm d s β α t) (mkm d' s' β' α' t') := by
  cases d <;> cases d' <;> simp [Compat, mkm] at h1 h2 ⊢ <;> simp_all

theorem finite_moves {X S : Type} [Finite X] [Finite S] :
    {m : Move X X S | m.β.length ≤ 2 ∧ m.α.length ≤ 2}.Finite := by
  have h1 : {l : List X | l.length ≤ 2}.Finite := List.finite_length_le X 2
  have h2 := ((Set.finite_univ (α := S)).prod (h1.prod (h1.prod
    ((Set.finite_univ (α := S)).prod (Set.finite_univ (α := Bool))))))
  refine (h2.preimage (f := fun m : Move X X S => (m.s, m.β, m.α, m.t, m.fwd)) ?_).subset ?_
  · rintro ⟨⟩ _ ⟨⟩ _ h
    simpa using h
  · rintro m ⟨h3, h4⟩
    simp [h3, h4]

/-- the sorted list of all moves -/
theorem exists_ms [Finite (Sy Γ Q)] [Finite (Sd Γ Q)] (δ : Q → Γ → Option (Q × Γ × Bool)) :
    ∃ ms : List (Move (Sy Γ Q) (Sy Γ Q) (Sd Γ Q)), ms.Pairwise Compat ∧
      ∀ m, m ∈ ms ↔ ∃ r d s β α t, A δ r d s β α t ∧ m = mkm d s β α t := by
  classical
  have hfin : ∀ r, {m | ∃ d s β α t, A δ r d s β α t ∧ m = mkm d s β α t}.Finite := by
    intro r
    refine finite_moves.subset ?_
    rintro m ⟨d, s, β, α, t, h, rfl⟩
    have := A_len h
    cases d <;> simp [mkm, this]
  refine ⟨(List.range 11).flatMap (fun r => (hfin r).toFinset.toList), ?_, ?_⟩
  · rw [List.pairwise_flatMap]
    constructor
    · intro r _
      refine (Finset.nodup_toList _).imp_of_mem ?_
      intro m m' hm hm' hne
      simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm hm'
      obtain ⟨d, s, β, α, t, h, rfl⟩ := hm
      obtain ⟨d', s', β', α', t', h', rfl⟩ := hm'
      refine compat_mkm (fun hd => ⟨fun ht hc => ?_, fun hs hc => ?_⟩) (fun hd hs hc => ?_)
      · obtain ⟨h1, h2, h3, h4, h5⟩ := A_in h h' ht hc
        subst h2 h3 h4 h5 ht
        exact hne rfl
      · obtain ⟨h1, h2, h3, h4, h5⟩ := A_out h h' hs hc
        subst h2 h3 h4 h5 hs
        exact hne rfl
      · exact lt_irrefl _ (A_io h h' hd hs hc)
    · refine List.pairwise_lt_range.imp ?_
      intro r r' hr m hm m' hm'
      simp only [Finset.mem_toList, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm hm'
      obtain ⟨d, s, β, α, t, h, rfl⟩ := hm
      obtain ⟨d', s', β', α', t', h', rfl⟩ := hm'
      refine compat_mkm (fun hd => ⟨fun ht hc => ?_, fun hs hc => ?_⟩) (fun hd hs hc => ?_)
      · have := (A_in h h' ht hc).1; omega
      · have := (A_out h h' hs hc).1; omega
      · have := A_io h h' hd hs hc; omega
  · intro m
    simp only [List.mem_flatMap, List.mem_range, Finset.mem_toList, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, _, d, s, β, α, t, h, rfl⟩
      exact ⟨r, d, s, β, α, t, h, rfl⟩
    · rintro ⟨r, d, s, β, α, t, h, rfl⟩
      exact ⟨r, A_rank h, d, s, β, α, t, h, rfl⟩

theorem rev_ms {ms : List (Move (Sy Γ Q) (Sy Γ Q) (Sd Γ Q))} (h1 : ms.Pairwise Compat)
    (h2 : ∀ m, m ∈ ms ↔ ∃ r d s β α t, A δ r d s β α t ∧ m = mkm d s β α t) : Rev ms := by
  refine ⟨h1, ?_, ?_⟩
  · intro m hm m' hm' hne he
    obtain ⟨r, d, s, β, α, t, h, rfl⟩ := (h2 m).1 hm
    obtain ⟨r', d', s', β', α', t', h', rfl⟩ := (h2 m').1 hm'
    have hA := A_dir h
    have hA' := A_dir h'
    cases d <;> cases d' <;> simp [mkm] at hne he <;> simp_all
  · intro m hm
    obtain ⟨r, d, s, β, α, t, h, rfl⟩ := (h2 m).1 hm
    have := A_len h
    cases d <;> simp [mkm, this]

theorem step_mk {X S : Type} {ms : List (Move X X S)} {d : Bool} {s t : S} {β α : List X}
    (hm : mkm d s β α t ∈ ms) (a b : List X) :
    Step ms (cf d a s (β ++ b)) (cf d (α ++ a) t b) := by
  cases d
  · exact Step.left _ hm rfl b a
  · exact Step.right _ hm rfl a b

theorem step_inv {X S : Type} {ms : List (Move X X S)} {c c' : Cfg X X S} (h : Step ms c c') :
    ∃ d s β α t a b, mkm d s β α t ∈ ms ∧ c = cf d a s (β ++ b) ∧ c' = cf d (α ++ a) t b := by
  cases h with
  | right m hm hf l r =>
    obtain ⟨s, β, α, t, fwd⟩ := m
    simp only at hf
    subst hf
    exact ⟨true, s, β, α, t, l, r, hm, rfl, rfl⟩
  | left m hm hf l r =>
    obtain ⟨s, β, α, t, fwd⟩ := m
    simp only at hf
    subst hf
    exact ⟨false, t, α, β, s, r, l, hm, rfl, rfl⟩

theorem cmp_of_append {X : Type} {v w a b : List X} (h : v ++ a = w ++ b) : Cmp v w :=
  List.prefix_or_prefix_of_prefix (List.prefix_append v a) (h ▸ List.prefix_append w b)

theorem pairwise_mem {X : Type} {R : X → X → Prop} {l : List X} (h : l.Pairwise R) {x y : X}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : R x y ∨ R y x := by
  induction h with
  | nil => simp at hx
  | cons h1 _ ih =>
    rcases List.mem_cons.1 hx with hx' | hx'
    · rcases List.mem_cons.1 hy with hy' | hy'
      · exact absurd (hx'.trans hy'.symm) hne
      · exact Or.inl (hx' ▸ h1 _ hy')
    · rcases List.mem_cons.1 hy with hy' | hy'
      · exact Or.inr (hy' ▸ h1 _ hx')
      · exact ih hx' hy'

/-- a reversible machine is deterministic -/
theorem step_det {J I S : Type} {ms : List (Move J I S)} (hr : Rev ms) {c c1 c2 : Cfg J I S}
    (h1 : Step ms c c1) (h2 : Step ms c c2) : c1 = c2 := by
  obtain ⟨hp, hc, -⟩ := hr
  cases h1 with
  | right m hm hf l r =>
    generalize he : (l, m.s, m.β ++ r) = c at h2
    cases h2 with
    | right m' hm' hf' l' r' =>
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, hs, hb⟩ := he
      by_cases hmm : m = m'
      · subst hmm
        rw [List.append_cancel_left hb]
      · rcases pairwise_mem hp hm hm' hmm with h | h
        · have := (h.2 hs (cmp_of_append hb)).1; simp_all
        · have := (h.2 hs.symm (cmp_of_append hb.symm)).1; simp_all
    | left m' hm' hf' l' r' =>
      simp only [Prod.mk.injEq] at he
      exact absurd he.2.1.symm (hc m' hm' m hm (by simp_all))
  | left m hm hf l r =>
    generalize he : (m.α ++ l, m.t, r) = c at h2
    cases h2 with
    | right m' hm' hf' l' r' =>
      simp only [Prod.mk.injEq] at he
      exact absurd he.2.1 (hc m hm m' hm' (by simp_all))
    | left m' hm' hf' l' r' =>
      simp only [Prod.mk.injEq] at he
      obtain ⟨hb, hs, rfl⟩ := he
      by_cases hmm : m = m'
      · subst hmm
        rw [List.append_cancel_left hb]
      · rcases pairwise_mem hp hm hm' hmm with h | h
        · have := (h.1 hs (cmp_of_append hb)).1; simp_all
        · have := (h.1 hs.symm (cmp_of_append hb.symm)).1; simp_all

/-- in a deterministic system a forward-closed set containing one of two connected points reaches the other's orbit -/
theorem common {X : Type} {R : X → X → Prop} (hdet : ∀ a b c, R a b → R a c → b = c) {x y : X}
    (h : EqvGen R x y) : ∃ z, ReflTransGen R x z ∧ ReflTransGen R y z := by
  have hcr : ∀ {a b c : X}, ReflTransGen R a b → ReflTransGen R a c → Join (ReflTransGen R) b c :=
    Relation.church_rosser
      (fun a b c hab hac => ⟨c, by rw [hdet a b c hab hac], ReflTransGen.refl⟩)
  induction h with
  | rel x y h => exact ⟨y, ReflTransGen.single h, ReflTransGen.refl⟩
  | refl x => exact ⟨x, ReflTransGen.refl, ReflTransGen.refl⟩
  | symm x y _ ih =>
    obtain ⟨z, h1, h2⟩ := ih
    exact ⟨z, h2, h1⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨u, h1, h2⟩ := ih1
    obtain ⟨v, h3, h4⟩ := ih2
    obtain ⟨w, h5, h6⟩ := hcr h2 h3
    exact ⟨w, h1.trans h5, h4.trans h6⟩

end Combinatorics

section Semantics
open Turing
variable {Γ Q : Type} [Inhabited Γ]

def dr : Bool → Dir
  | true => Dir.right
  | false => Dir.left

/-- the machine `δ` (write, then move) halts from state `q` and tape `T` -/
inductive H (δ : Q → Γ → Option (Q × Γ × Bool)) : Q → Tape Γ → Prop
  | stop (q : Q) (T : Tape Γ) (h : δ q T.head = none) : H δ q T
  | step (q : Q) (T : Tape Γ) (q' : Q) (x' : Γ) (d : Bool) (h : δ q T.head = some (q', x', d))
      (hH : H δ q' ((T.write x').move (dr d))) : H δ q T

/-- the tape with `B` ahead (including the head) and `A` behind, in direction `d` -/
def TP (d : Bool) (A B : ListBlank Γ) : Tape Γ :=
  match d with
  | true => ⟨B.head, A, B.tail⟩
  | false => ⟨B.head, B.tail, A⟩

theorem TP_head (d : Bool) (A B : ListBlank Γ) : (TP d A B).head = B.head := by
  cases d <;> rfl

theorem TP_same (d : Bool) (A B : ListBlank Γ) (x : Γ) :
    ((TP d A B).write x).move (dr d) = TP d (A.cons x) B.tail := by
  cases d <;> rfl

theorem TP_turn (d : Bool) (A B : ListBlank Γ) (x : Γ) :
    ((TP d A B).write x).move (dr (!d)) = TP (!d) (B.tail.cons x) A := by
  cases d <;> rfl

/-- the bottom marker sits exactly at the bottom -/
def WF : List (Sy Γ Q) → Prop
  | [] => False
  | .e :: l => l = []
  | .g _ :: l => WF l
  | .h _ _ _ _ :: l => WF l

/-- the tape letters of a stack -/
def sp : List (Sy Γ Q) → ListBlank Γ
  | [] => ListBlank.mk []
  | .e :: l => sp l
  | .g x :: l => (sp l).cons x
  | .h _ _ _ _ :: l => sp l

theorem cons_default : (ListBlank.mk ([] : List Γ)).cons default = ListBlank.mk [] := by
  have := ListBlank.cons_head_tail (ListBlank.mk ([] : List Γ))
  simpa using this

theorem cf_not {X S : Type} (d : Bool) (a : List X) (s : S) (b : List X) :
    cf (!d) a s b = cf d b s a := by
  cases d <;> rfl

variable (δ : Q → Γ → Option (Q × Γ × Bool)) (ms : List (Move (Sy Γ Q) (Sy Γ Q) (Sd Γ Q)))

/-- the two copies of a configuration are connected -/
def G (d : Bool) (a : List (Sy Γ Q)) (s : St1 Γ Q) (b : List (Sy Γ Q)) : Prop :=
  EqvGen (Step ms) (cf d a (.f s) b) (cf d a (.b s) b)

variable {δ ms}

omit [Inhabited Γ] in
theorem G_not (d : Bool) (a : List (Sy Γ Q)) (s : St1 Γ Q) (b : List (Sy Γ Q)) :
    G ms (!d) a s b ↔ G ms d b s a := by
  simp only [G, cf_not]

theorem pull (hA : ∀ {r d s β α t}, A δ r d s β α t → ∀ a b, Step ms (cf d a s (β ++ b)) (cf d (α ++ a) t b))
    {r d s β α t} (h : F δ r d s β α t) (a b : List (Sy Γ Q)) (hG : G ms d (α ++ a) t b) :
    G ms d a s (β ++ b) := by
  have h1 := hA (A.f _ _ _ _ _ _ h) a b
  have h2 := hA (A.b _ _ _ _ _ _ h) b a
  rw [cf_not, cf_not] at h2
  exact (EqvGen.rel _ _ h1).trans _ _ _ (hG.trans _ _ _ (EqvGen.rel _ _ h2))

theorem G_st (hA : ∀ {r d s β α t}, A δ r d s β α t → ∀ a b, Step ms (cf d a s (β ++ b)) (cf d (α ++ a) t b))
    {q : Q} {d : Bool} {T : Tape Γ}
    (hK : ∀ (a : List (Sy Γ Q)) (x : Γ) (b' : List (Sy Γ Q)) (bb : Bool), WF a → WF b' →
      TP d (sp a) (sp (.g x :: b')) = T → G ms d a (.st bb d q) (.g x :: b')) :
    ∀ (b a : List (Sy Γ Q)), WF a → WF b → TP d (sp a) (sp b) = T → G ms d a (.st false d q) b := by
  intro b
  induction b with
  | nil => intro a _ hb; exact hb.elim
  | cons c b ih =>
    intro a ha hb hT
    cases c with
    | g x => exact hK a x b false ha hb hT
    | h q1 d1 b1 x1 =>
      exact pull hA (F.skip d q q1 d1 b1 x1) a b (ih (.h q1 d1 b1 x1 :: a) ha hb hT)
    | e =>
      have hb' : b = [] := hb
      subst hb'
      refine pull hA (F.fin d q) a [] ?_
      rw [← Bool.not_not d, G_not]
      have h1 : G ms (!d) ([.g default, .e] ++ []) (.st true d q) a := by
        rw [G_not]
        refine hK a default [.e] true ha rfl ?_
        rw [← hT]
        simp only [sp, cons_default]
      have h2 := pull hA (F.ext d q) [] a h1
      simpa using h2

theorem G_core (hA : ∀ {r d s β α t}, A δ r d s β α t → ∀ a b, Step ms (cf d a s (β ++ b)) (cf d (α ++ a) t b))
    {q : Q} {T : Tape Γ} (hH : H δ q T) :
    ∀ (d : Bool) (a : List (Sy Γ Q)) (x : Γ) (b : List (Sy Γ Q)) (bb : Bool), WF a → WF b →
      TP d (sp a) (sp (.g x :: b)) = T → G ms d a (.st bb d q) (.g x :: b) := by
  induction hH with
  | stop q T h =>
    intro d a x b bb ha hb hT
    subst hT
    have hn : δ q x = none := by simpa [TP_head, sp] using h
    have h1 := hA (A.br1 d bb q x hn) a b
    have h2 := hA (A.br2 d bb q x hn) b a
    rw [cf_not, cf_not] at h2
    exact (EqvGen.rel _ _ h1).trans _ _ _ (EqvGen.rel _ _ h2)
  | step q T q' x' d' h _ ih =>
    intro d a x b bb ha hb hT
    subst hT
    have hn : δ q x = some (q', x', d') := by simpa [TP_head, sp] using h
    by_cases hd : d' = d
    · subst hd
      refine pull hA (F.go d' bb q x q' x' hn) a b ?_
      refine G_st hA (ih d') b _ ha hb ?_
      rw [TP_same]
      simp [sp]
    · have hd' : d' = !d := by cases d <;> cases d' <;> simp_all
      subst hd'
      refine pull hA (F.trn d bb q x q' x' hn) a b ?_
      rw [← G_not]
      refine pull hA (F.bak d bb q x q' x' hn) b a ?_
      refine G_st hA (ih (!d)) a _ hb ha ?_
      rw [TP_turn]
      simp [sp]

/-- the configurations of the f-copy from which the machine does not halt -/
def N (δ : Q → Γ → Option (Q × Γ × Bool)) : Cfg (Sy Γ Q) (Sy Γ Q) (Sd Γ Q) → Prop
  | c => ∃ d a b, (∃ q, c = cf d a (.f (.st false d q)) b ∧ WF a ∧ WF b ∧ ¬ H δ q (TP d (sp a) (sp b))) ∨
      (∃ q x, c = cf d a (.f (.st true d q)) (.g x :: b) ∧ WF a ∧ WF b ∧
        ¬ H δ q (TP d (sp a) (sp (.g x :: b)))) ∨
      (∃ q, c = cf d (.e :: a) (.f (.ex d q)) [] ∧ WF a ∧ ¬ H δ q (TP d (sp a) (ListBlank.mk []))) ∨
      (∃ q bb x q' x', c = cf d (.e :: a) (.f (.tu d q bb x)) b ∧ WF a ∧ WF b ∧
        δ q x = some (q', x', !d) ∧ ¬ H δ q' (TP (!d) (sp (.g x' :: b)) (sp a)))

theorem cf_inj {X S : Type} {d : Bool} {a a' b b' : List X} {s s' : S}
    (h : cf d a s b = cf d a' s' b') : a = a' ∧ s = s' ∧ b = b' := by
  cases d <;> simp [cf] at h <;> simp [h]

theorem cf_state {X S : Type} {d d' : Bool} {a a' b b' : List X} {s s' : S}
    (h : cf d a s b = cf d' a' s' b') : s = s' := by
  cases d <;> cases d' <;> simp [cf] at h <;> simp [h]

theorem N_st {d : Bool} {a b : List (Sy Γ Q)} {q : Q} (h : N δ (cf d a (.f (.st false d q)) b)) :
    WF a ∧ WF b ∧ ¬ H δ q (TP d (sp a) (sp b)) := by
  obtain ⟨d', a', b', h | h | h | h⟩ := h
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨rfl, -, rfl⟩ := cf_inj hc
    exact h
  · obtain ⟨q', x, hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', bb, x, q'', x', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs

theorem N_bl {d : Bool} {a b : List (Sy Γ Q)} {q : Q} (h : N δ (cf d a (.f (.st true d q)) b)) :
    ∃ x b', b = .g x :: b' ∧ WF a ∧ WF b' ∧ ¬ H δ q (TP d (sp a) (sp b)) := by
  obtain ⟨d', a', b', h | h | h | h⟩ := h
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', x, hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨rfl, -, rfl⟩ := cf_inj hc
    exact ⟨x, b', rfl, h⟩
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', bb, x, q'', x', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs

theorem N_ex {d : Bool} {a b : List (Sy Γ Q)} {q : Q} (h : N δ (cf d a (.f (.ex d q)) b)) :
    ∃ a', a = .e :: a' ∧ b = [] ∧ WF a' ∧ ¬ H δ q (TP d (sp a') (ListBlank.mk [])) := by
  obtain ⟨d', a', b', h | h | h | h⟩ := h
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', x, hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨rfl, -, rfl⟩ := cf_inj hc
    exact ⟨a', rfl, rfl, h⟩
  · obtain ⟨q', bb, x, q'', x', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs

theorem N_tu {d bb : Bool} {a b : List (Sy Γ Q)} {q : Q} {x : Γ}
    (h : N δ (cf d a (.f (.tu d q bb x)) b)) :
    ∃ a' q' x', a = .e :: a' ∧ WF a' ∧ WF b ∧ δ q x = some (q', x', !d) ∧
      ¬ H δ q' (TP (!d) (sp (.g x' :: b)) (sp a')) := by
  obtain ⟨d', a', b', h | h | h | h⟩ := h
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', x, hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
  · obtain ⟨q', bb, x, q'', x', hc, h⟩ := h
    have hs := cf_state hc
    simp at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    obtain ⟨rfl, -, rfl⟩ := cf_inj hc
    exact ⟨a', q'', x', rfl, h⟩

theorem N_f {c} (h : N δ c) : ∃ s, c.2.1 = .f s := by
  obtain ⟨d', a', b', h | h | h | h⟩ := h
  · obtain ⟨q', rfl, h⟩ := h
    cases d' <;> exact ⟨_, rfl⟩
  · obtain ⟨q', x, rfl, h⟩ := h
    cases d' <;> exact ⟨_, rfl⟩
  · obtain ⟨q', rfl, h⟩ := h
    cases d' <;> exact ⟨_, rfl⟩
  · obtain ⟨q', bb, x, q'', x', rfl, h⟩ := h
    cases d' <;> exact ⟨_, rfl⟩

/-- a halting or moving letter in front of a non-halting configuration -/
theorem N_front {bb d : Bool} {a b : List (Sy Γ Q)} {q : Q} {x : Γ}
    (h : N δ (cf d a (.f (.st bb d q)) (.g x :: b))) :
    WF a ∧ WF b ∧ ¬ H δ q (TP d (sp a) (sp (.g x :: b))) := by
  cases bb
  · exact N_st h
  · obtain ⟨x', b', he, h1, h2, h3⟩ := N_bl h
    simp at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨h1, h2, h3⟩

theorem N_step {r d s β α t} (h : A δ r d s β α t) (a b : List (Sy Γ Q))
    (hN : N δ (cf d a s (β ++ b))) : N δ (cf d (α ++ a) t b) := by
  cases h with
  | f _ _ _ _ _ _ h =>
    cases h with
    | skip d q q1 d1 b1 x1 =>
      obtain ⟨h1, h2, h3⟩ := N_st hN
      exact ⟨d, _, b, Or.inl ⟨q, rfl, h1, h2, h3⟩⟩
    | fin d q =>
      obtain ⟨h1, h2, h3⟩ := N_st hN
      have h2' : b = [] := h2
      subst h2'
      exact ⟨d, a, [], Or.inr (Or.inr (Or.inl ⟨q, rfl, h1, h3⟩))⟩
    | ext d q =>
      rw [cf_not] at hN ⊢
      obtain ⟨a', h1, rfl, h2, h3⟩ := N_ex hN
      simp at h1
      subst h1
      refine ⟨d, b, [.e], Or.inr (Or.inl ⟨q, default, rfl, h2, rfl, ?_⟩)⟩
      simpa only [sp, cons_default] using h3
    | go d bb q x q' x' hd =>
      obtain ⟨h1, h2, h3⟩ := N_front hN
      refine ⟨d, _, b, Or.inl ⟨q', rfl, h1, h2, fun h => h3 ?_⟩⟩
      refine H.step _ _ q' x' d (by simpa [TP_head, sp] using hd) ?_
      rw [TP_same]
      simpa [sp] using h
    | trn d bb q x q' x' hd =>
      obtain ⟨h1, h2, h3⟩ := N_front hN
      refine ⟨d, a, b, Or.inr (Or.inr (Or.inr ⟨q, bb, x, q', x', rfl, h1, h2, hd, fun h => h3 ?_⟩))⟩
      refine H.step _ _ q' x' (!d) (by simpa [TP_head, sp] using hd) ?_
      rw [TP_turn]
      simpa [sp] using h
    | bak d bb q x q' x' hd =>
      rw [cf_not] at hN
      obtain ⟨a', q1, x1, h1, h2, h3, h4, h5⟩ := N_tu hN
      simp at h1
      subst h1
      rw [hd] at h4
      simp at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact ⟨!d, _, b, Or.inl ⟨q', rfl, h3, h2, h5⟩⟩
  | b _ d _ _ _ _ h =>
    obtain ⟨s, hs⟩ := N_f hN
    cases d <;> simp [cf] at hs
  | br1 d bb q x hd =>
    obtain ⟨h1, h2, h3⟩ := N_front hN
    exact absurd (H.stop _ _ (by simpa [TP_head, sp] using hd)) h3
  | br2 d bb q x hd =>
    obtain ⟨s, hs⟩ := N_f hN
    cases d <;> simp [cf] at hs

/-- the b-copy is closed under steps -/
theorem b_step {r d s β α t} (h : A δ r d s β α t) (hs : ∃ s', s = .b s') : ∃ t', t = .b t' := by
  obtain ⟨s', rfl⟩ := hs
  cases h with
  | b _ _ s _ _ _ h => exact ⟨s, rfl⟩

end Semantics

section Normal
open Turing
variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

/-- write steps become a move to the right and a move back -/
def nd (M : TM0.Machine Γ Λ) : Λ ⊕ Λ → Γ → Option ((Λ ⊕ Λ) × Γ × Bool)
  | .inl q, x => match M q x with
    | none => none
    | some (q', .move Dir.right) => some (.inl q', x, true)
    | some (q', .move Dir.left) => some (.inl q', x, false)
    | some (q', .write y) => some (.inr q', y, true)
  | .inr q, x => some (.inl q, x, false)

/-- the TM0 configuration represented by a state of the normalized machine -/
def un : Λ ⊕ Λ → Tape Γ → TM0.Cfg Γ Λ
  | .inl q, T => ⟨q, T⟩
  | .inr q, T => ⟨q, T.move Dir.left⟩

theorem dom_of_H (M : TM0.Machine Γ Λ) {q : Λ ⊕ Λ} {T : Tape Γ} (h : H (nd M) q T) :
    ∃ c, StateTransition.Reaches (TM0.step M) (un q T) c ∧ TM0.step M c = none := by
  induction h with
  | stop q T h =>
    cases q with
    | inl q =>
      refine ⟨_, ReflTransGen.refl, ?_⟩
      simp only [un, TM0.step, Option.map_eq_none_iff]
      revert h
      simp only [nd]
      split <;> simp_all
    | inr q => simp [nd] at h
  | step q T q' x' d h _ ih =>
    obtain ⟨c, h1, h2⟩ := ih
    refine ⟨c, ?_, h2⟩
    cases q with
    | inl q =>
      refine ReflTransGen.head ?_ h1
      simp only [nd] at h
      split at h
      · simp at h
      · next q1 he =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [un, TM0.step, he, dr, Tape.write_self]
      · next q1 he =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [un, TM0.step, he, dr, Tape.write_self]
      · next q1 y he =>
        simp at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [un, TM0.step, he, dr, Tape.move_right_left]
    | inr q =>
      simp only [nd, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simpa [un, dr, Tape.write_self] using h1

theorem H_of_dom (M : TM0.Machine Γ Λ) {c c' : TM0.Cfg Γ Λ}
    (h : StateTransition.Reaches (TM0.step M) c c') (h' : TM0.step M c' = none) :
    H (nd M) (.inl c.q) c.Tape := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    obtain ⟨q, T⟩ := c'
    refine H.stop _ _ ?_
    simp only [TM0.step, Option.map_eq_none_iff] at h'
    simp [nd, h']
  | head h _ ih =>
    rename_i a b _
    obtain ⟨q, T⟩ := a
    simp only [TM0.step, Option.mem_def, Option.map_eq_some_iff] at h
    obtain ⟨⟨q', s⟩, he, rfl⟩ := h
    cases s with
    | move d =>
      cases d with
      | left =>
        refine H.step _ _ (.inl q') T.head false (by simp [nd, he]) ?_
        simpa [dr, Tape.write_self] using ih
      | right =>
        refine H.step _ _ (.inl q') T.head true (by simp [nd, he]) ?_
        simpa [dr, Tape.write_self] using ih
    | write y =>
      refine H.step _ _ (.inr q') y true (by simp [nd, he]) ?_
      refine H.step _ _ (.inl q') _ false (by simp [nd]; rfl) ?_
      simpa [dr, Tape.write_self, Tape.move_right_left] using ih

theorem H_iff (M : TM0.Machine Γ Λ) (w : List Γ) :
    H (nd M) (.inl default) (Tape.mk₁ w) ↔ (TM0.eval M w).Dom := by
  have h1 : (TM0.eval M w).Dom ↔ (StateTransition.eval (TM0.step M) (TM0.init w)).Dom := Iff.rfl
  rw [h1, Part.dom_iff_mem]
  constructor
  · intro h
    obtain ⟨c, h2, h3⟩ := dom_of_H M h
    exact ⟨c, StateTransition.mem_eval.2 ⟨h2, h3⟩⟩
  · rintro ⟨c, hc⟩
    obtain ⟨h2, h3⟩ := StateTransition.mem_eval.1 hc
    exact H_of_dom M h2 h3

end Normal

section Final
open Turing

instance finSy {Γ Q : Type} [Finite Γ] [Finite Q] : Finite (Sy Γ Q) := by
  refine Finite.of_injective (β := Option (Γ ⊕ (Q × Bool × Bool × Γ)))
    (fun s => match s with
      | .g x => some (.inl x)
      | .h q d b x => some (.inr (q, d, b, x))
      | .e => none) ?_
  intro s t
  cases s <;> cases t <;> simp

instance finSt1 {Γ Q : Type} [Finite Γ] [Finite Q] : Finite (St1 Γ Q) := by
  refine Finite.of_injective (β := (Bool × Bool × Q) ⊕ ((Bool × Q) ⊕ (Bool × Q × Bool × Γ)))
    (fun s => match s with
      | .st b d q => .inl (b, d, q)
      | .ex d q => .inr (.inl (d, q))
      | .tu d q b x => .inr (.inr (d, q, b, x))) ?_
  intro s t
  cases s <;> cases t <;> simp

instance finSd {Γ Q : Type} [Finite Γ] [Finite Q] : Finite (Sd Γ Q) := by
  refine Finite.of_injective (β := St1 Γ Q ⊕ (St1 Γ Q ⊕ (Bool × Q × Bool × Γ)))
    (fun s => match s with
      | .f s => .inl s
      | .b s => .inr (.inl s)
      | .br d q b x => .inr (.inr (d, q, b, x))) ?_
  intro s t
  cases s <;> cases t <;> simp

theorem WF_word {Γ Q : Type} (w : List Γ) : WF (w.map Sy.g ++ [(Sy.e : Sy Γ Q)]) := by
  induction w with
  | nil => rfl
  | cons x w ih => exact ih

theorem sp_word {Γ Q : Type} [Inhabited Γ] (w : List Γ) :
    sp (w.map Sy.g ++ [(Sy.e : Sy Γ Q)]) = ListBlank.mk w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp only [List.map_cons, List.cons_append, sp, ih, ListBlank.cons_mk]

theorem exists_machine {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] [Fintype Γ] [Fintype Λ]
    (M : Turing.TM0.Machine Γ Λ) :
    ∃ (J I S : Type) (_ : Fintype J) (_ : Fintype I) (_ : Fintype S) (ms : List (Move J I S))
      (l0 : List J) (tp : Γ → I) (e : I) (s1 s2 : S),
      Rev ms ∧ ∀ w : List Γ, Relation.EqvGen (Step ms) (l0, s1, w.map tp ++ [e])
        (l0, s2, w.map tp ++ [e]) ↔ (Turing.TM0.eval M w).Dom := by
  obtain ⟨ms, h1, h2⟩ := exists_ms (nd M)
  have hrev := rev_ms h1 h2
  have hA : ∀ {r d s β α t}, A (nd M) r d s β α t →
      ∀ a b, Step ms (cf d a s (β ++ b)) (cf d (α ++ a) t b) :=
    fun h a b => step_mk ((h2 _).2 ⟨_, _, _, _, _, _, h, rfl⟩) a b
  have hinv : ∀ {c c'}, Step ms c c' → ∃ r d s β α t a b, A (nd M) r d s β α t ∧
      c = cf d a s (β ++ b) ∧ c' = cf d (α ++ a) t b := by
    intro c c' h
    obtain ⟨d, s, β, α, t, a, b, hm, hc, hc'⟩ := step_inv h
    obtain ⟨r, d', s', β', α', t', h', he⟩ := (h2 _).1 hm
    have : d = d' ∧ s = s' ∧ β = β' ∧ α = α' ∧ t = t' := by
      cases d <;> cases d' <;> simp [mkm] at he <;> simp [he]
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := this
    exact ⟨r, d, s, β, α, t, a, b, h', hc, hc'⟩
  refine ⟨_, _, _, Fintype.ofFinite _, Fintype.ofFinite _, Fintype.ofFinite _, ms, [Sy.e], Sy.g, Sy.e,
    .f (.st false true (.inl default)), .b (.st false true (.inl default)), hrev, fun w => ?_⟩
  rw [← H_iff]
  have hT : TP true (sp [(Sy.e : Sy Γ (Λ ⊕ Λ))]) (sp (w.map Sy.g ++ [(Sy.e : Sy Γ (Λ ⊕ Λ))])) = Tape.mk₁ w := by
    rw [sp_word]; rfl
  constructor
  · intro h
    by_contra hH
    obtain ⟨z, hz1, hz2⟩ := common (R := Step ms) (fun a b c h1 h2 => step_det hrev h1 h2) h
    have hN : N (nd M) z := by
      have h0 : N (nd M) ([Sy.e], .f (.st false true (.inl default)), w.map Sy.g ++ [Sy.e]) :=
        ⟨true, [Sy.e], w.map Sy.g ++ [Sy.e], Or.inl ⟨.inl default, rfl, rfl, WF_word w, by rwa [hT]⟩⟩
      clear hz2 h
      induction hz1 with
      | refl => exact h0
      | tail _ hs ih =>
        obtain ⟨r, d, s, β, α, t, a, b, h', rfl, rfl⟩ := hinv hs
        exact N_step h' a b ih
    have hB : ∃ s, z.2.1 = .b s := by
      clear hz1 h hN
      induction hz2 with
      | refl => exact ⟨_, rfl⟩
      | tail _ hs ih =>
        obtain ⟨r, d, s, β, α, t, a, b, h', rfl, rfl⟩ := hinv hs
        have : ∃ s', s = .b s' := by cases d <;> exact ih
        have := b_step h' this
        cases d <;> exact this
    obtain ⟨s, hs⟩ := N_f hN
    obtain ⟨s', hs'⟩ := hB
    rw [hs] at hs'
    simp at hs'
  · intro h
    exact G_st hA (G_core hA h true) (w.map Sy.g ++ [Sy.e]) [Sy.e] rfl (WF_word w) hT

end Final

end OMA.TC

namespace OMA.TD
open Turing

/-! ### restriction of a machine to a finite support -/

theorem restrict {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (M : TM0.Machine Γ Λ) (S : Finset Λ)
    (hS : TM0.Supports M (↑S : Set Λ)) :
    ∃ (Λ0 : Type) (_ : Inhabited Λ0) (_ : Fintype Λ0) (M0 : TM0.Machine Γ Λ0),
      ∀ L : List Γ, (TM0.eval M0 L).Dom ↔ (TM0.eval M L).Dom := by
  classical
  have hd : default ∈ S := hS.1
  let i1 : Inhabited {q // q ∈ S} := ⟨⟨default, hd⟩⟩
  let f : PointedMap Γ Γ := ⟨id, rfl⟩
  let g1 : PointedMap Λ {q // q ∈ S} := ⟨fun q => if h : q ∈ S then ⟨q, h⟩ else default, dif_pos hd⟩
  have hg : ∀ q ∈ (↑S : Set Λ), ((g1 q : {q // q ∈ S}) : Λ) = q := by
    intro q hq
    have hq : q ∈ S := hq
    show ((if h : q ∈ S then (⟨q, h⟩ : {q // q ∈ S}) else default : {q // q ∈ S}) : Λ) = q
    rw [dif_pos hq]
  refine ⟨{q // q ∈ S}, i1, inferInstance, TM0.Machine.map M f f g1 Subtype.val, fun L => ?_⟩
  have H := TM0.Machine.map_respects M f f g1 Subtype.val hS (fun _ => rfl) hg
  have e : TM0.Cfg.map f g1 (TM0.init L) = TM0.init L := by
    have := TM0.map_init f g1 L
    rw [this]
    congr 1
    exact List.map_id L
  have := StateTransition.tr_eval_dom H (a₁ := TM0.init L) (a₂ := TM0.init L) ⟨hS.1, e⟩
  exact this

/-! ### from stacks to one tape -/

theorem tm2_to_tm0 {K : Type} {Γ : K → Type} {Λ σ : Type} [DecidableEq K] [Fintype K] [∀ k, Fintype (Γ k)]
    [Inhabited Λ] [Fintype σ] [Inhabited σ] (M : Λ → TM2.Stmt Γ Λ σ) (S : Finset Λ) (hS : TM2.Supports M S) (k : K) :
    ∃ (Λ0 : Type) (_ : Inhabited Λ0) (_ : Fintype Λ0) (M0 : TM0.Machine (TM2to1.Γ' K Γ) Λ0),
      ∀ L : List (Γ k), (TM0.eval M0 (TM2to1.trInit k L)).Dom ↔ (TM2.eval M k L).Dom := by
  obtain ⟨Λ0, i1, i2, M0, h⟩ := restrict _ _ (TM1to0.tr_supports (TM2to1.tr M) (TM2to1.tr_supports M hS))
  refine ⟨Λ0, i1, i2, M0, fun L => ?_⟩
  rw [h, TM1to0.tr_eval, TM2to1.tr_eval_dom]

/-! ### the fixed program -/

def f0 : ℕ →. ℕ := fun n => Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0

theorem f0_partrec : Partrec f0 :=
  Nat.Partrec.Code.eval_part.comp (Primrec.ofNat Nat.Partrec.Code).to_comp (Computable.const 0)

theorem exists_prog : ∃ C : ToPartrec.Code, ∀ n : ℕ, (C.eval [n]).Dom ↔ (f0 n).Dom := by
  obtain ⟨C, hC⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.2 f0_partrec)
  refine ⟨C, fun n => ?_⟩
  have h := hC ⟨[n], rfl⟩
  have h : C.eval [n] = pure <$> f0 n := h
  rw [h]
  exact Iff.rfl

theorem elim_init (L : List PartrecToTM2.Γ') :
    Function.update (fun _ : PartrecToTM2.K' => ([] : List PartrecToTM2.Γ')) PartrecToTM2.K'.main L =
      PartrecToTM2.K'.elim L [] [] [] := by
  funext k
  cases k <;> rfl

theorem tm2_dom (C : ToPartrec.Code) (v : List ℕ) :
    (@TM2.eval PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') PartrecToTM2.Λ' (Option PartrecToTM2.Γ')
      ⟨PartrecToTM2.trNormal C PartrecToTM2.Cont'.halt⟩ _ _ PartrecToTM2.tr PartrecToTM2.K'.main
        (PartrecToTM2.trList v)).Dom ↔ (C.eval v).Dom := by
  have h := PartrecToTM2.tr_eval C v
  have e : @TM2.init PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') PartrecToTM2.Λ' (Option PartrecToTM2.Γ')
      ⟨PartrecToTM2.trNormal C PartrecToTM2.Cont'.halt⟩ _ _ PartrecToTM2.K'.main (PartrecToTM2.trList v) =
      PartrecToTM2.init C v := by
    unfold TM2.init PartrecToTM2.init
    rw [elim_init]
    rfl
  unfold TM2.eval
  rw [e]
  have h2 : (StateTransition.eval (TM2.step PartrecToTM2.tr) (PartrecToTM2.init C v)).Dom ↔ (C.eval v).Dom := by
    rw [h]; exact Iff.rfl
  exact h2

/-! ### the input is computable -/

theorem primrec_bits : Primrec Nat.bits := by
  have h : Primrec₂ (fun (_ : Unit) (n : ℕ) => Nat.bits n) := by
    refine Primrec.nat_strong_rec _
      (g := fun _ l => if l.length = 0 then some [] else (l[l.length.div2]?).map (fun r => l.length.bodd :: r)) ?_ ?_
    · refine Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 0))
        (Primrec.const (some [])) ?_
      refine Primrec.option_map (Primrec.list_getElem?.comp Primrec.snd
        (Primrec.nat_div2.comp (Primrec.list_length.comp Primrec.snd))) ?_
      exact Primrec.list_cons.comp (Primrec.nat_bodd.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
        Primrec.snd
    · intro _ n
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : n.div2 < n := by rw [Nat.div2_val]; omega
        have h2 : Nat.bits n = n.bodd :: Nat.bits n.div2 := by
          conv_lhs => rw [← Nat.bit_bodd_div2 n]
          refine Nat.bits_append_bit _ _ ?_
          intro h0
          by_contra hb
          apply hn
          rw [← Nat.bit_bodd_div2 n, h0]
          simp at hb
          simp [hb]
        simp [hn, h1, h2]
  exact h.comp (Primrec.const ()) Primrec.id

def bt (b : Bool) : PartrecToTM2.Γ' := cond b .bit1 .bit0

theorem trPos (p : PosNum) : PartrecToTM2.trPosNum p = (Nat.bits (p : ℕ)).map bt := by
  induction p with
  | one => simp [PartrecToTM2.trPosNum, bt]
  | bit0 p ih =>
    have h : ((p.bit0 : PosNum) : ℕ) = 2 * (p : ℕ) := by rw [PosNum.cast_bit0]; omega
    have h0 : (p : ℕ) ≠ 0 := (PosNum.to_nat_pos p).ne'
    rw [h, Nat.bit0_bits _ h0, PartrecToTM2.trPosNum, ih]; rfl
  | bit1 p ih =>
    have h : ((p.bit1 : PosNum) : ℕ) = 2 * (p : ℕ) + 1 := by rw [PosNum.cast_bit1]; omega
    rw [h, Nat.bit1_bits, PartrecToTM2.trPosNum, ih]; rfl

theorem trNat_bits (n : ℕ) : PartrecToTM2.trNat n = (Nat.bits n).map bt := by
  have h : PartrecToTM2.trNum (n : Num) = (Nat.bits ((n : Num) : ℕ)).map bt := by
    cases (n : Num) with
    | zero => simp [PartrecToTM2.trNum]
    | pos p => exact trPos p
  rw [Num.to_of_nat] at h
  exact h

theorem inp_computable (num : TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') → ℕ) :
    Computable (fun c : Nat.Partrec.Code =>
      (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c])).map num) := by
  let h : PartrecToTM2.Γ' → TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') :=
    fun a => (false, Function.update (fun _ => none) PartrecToTM2.K'.main (some a))
  have e : ∀ c : Nat.Partrec.Code,
      num (true, (h PartrecToTM2.Γ'.cons).2) :: (Nat.bits (Encodable.encode c)).reverse.map (fun b => num (h (bt b))) =
      (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c])).map num := by
    intro c
    have e1 : PartrecToTM2.trList [Encodable.encode c] =
        (PartrecToTM2.Γ'.cons :: (Nat.bits (Encodable.encode c)).reverse.map bt).reverse := by
      simp [trNat_bits]
    have e2 : ∀ r : List PartrecToTM2.Γ', (TM2to1.trInit (Γ := fun _ => PartrecToTM2.Γ') PartrecToTM2.K'.main
        (PartrecToTM2.Γ'.cons :: r).reverse).map num = num (true, (h PartrecToTM2.Γ'.cons).2) :: (r.map h).map num := by
      intro r
      unfold TM2to1.trInit
      rw [List.reverse_reverse]
      rfl
    rw [e1, e2, List.map_map, List.map_map]
    rfl
  refine Computable.of_eq (Primrec.to_comp ?_) e
  refine Primrec.list_cons.comp (Primrec.const _) ?_
  refine Primrec.list_map (Primrec.list_reverse.comp (primrec_bits.comp Primrec.encode)) ?_
  exact ((Primrec.dom_finite (fun b : Bool => num (h (bt b)))).comp Primrec.snd).to₂

theorem exists_tm0 : ∃ (Γ Λ : Type) (_ : Inhabited Γ) (_ : Inhabited Λ) (_ : Fintype Γ) (_ : Fintype Λ)
    (M : Turing.TM0.Machine Γ Λ) (num : Γ → ℕ) (inp : Nat.Partrec.Code → List Γ), Function.Injective num ∧
    Computable (fun c => (inp c).map num) ∧
    ∀ c, (Turing.TM0.eval M (inp c)).Dom ↔ (Nat.Partrec.Code.eval c 0).Dom := by
  obtain ⟨C, hC⟩ := exists_prog
  let fK : Fintype PartrecToTM2.K' := ⟨{.main, .rev, .aux, .stack}, by intro x; cases x <;> simp⟩
  obtain ⟨Λ0, i1, i2, M0, h⟩ := @tm2_to_tm0 PartrecToTM2.K' (fun _ => PartrecToTM2.Γ') PartrecToTM2.Λ'
    (Option PartrecToTM2.Γ') _ _ _ ⟨PartrecToTM2.trNormal C PartrecToTM2.Cont'.halt⟩ _ _ PartrecToTM2.tr
    (PartrecToTM2.codeSupp C PartrecToTM2.Cont'.halt) (PartrecToTM2.tr_supports C PartrecToTM2.Cont'.halt)
    PartrecToTM2.K'.main
  refine ⟨TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ'), Λ0, inferInstance, i1, inferInstance, i2, M0,
    fun a => (Fintype.equivFin _ a).val, fun c => TM2to1.trInit PartrecToTM2.K'.main (PartrecToTM2.trList [Encodable.encode c]),
    ?_, inp_computable _, ?_⟩
  · intro a b hab
    exact (Fintype.equivFin _).injective (Fin.ext hab)
  · intro c
    rw [h, tm2_dom, hC]
    unfold f0
    rw [Denumerable.ofNat_encode]

end OMA.TD

namespace OMA.TF
open OMA.S_mo_286831 OMA.T OMA.H9 Relation

/-- No word is idempotent when the two configuration words are not connected. -/
theorem no_idem {J I S : Type} (ms : List (Move J I S)) (hrev : Rev ms) (c c' : Cfg J I S)
    (h : ¬ EqvGen (Step ms) c c') (e : Word ms) (he : e ≠ []) :
    ¬ Sim (sys ms (cw ms c) (cw ms c')) (e ++ e) e := by
  intro hs
  have hG := OMA.TB.good_sys ms hrev (cw ms c) (cw ms c') (OMA.TB.cw_path ms c) (OMA.TB.cw_path ms c')
    (OMA.TB.cw_letters ms c) (OMA.TB.cw_letters ms c') (fun hm => h ((OMA.TB.meq_cw ms _ _ c c').1 hm))
  have hs' := (OMA.TL.sim_iff_estep (sys ms (cw ms c) (cw ms c')) (e ++ e) e).2 hs
  obtain ⟨a, z, hz⟩ := OMA.TL.claimL (by
    intro a w w' h1 h2
    rcases h1 with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;> rcases h2 with ⟨k', hk, rfl⟩ | ⟨k', hk, rfl⟩ <;>
      cases k <;> cases k' <;> simp_all [sys]) (by
    intro a w h1
    rcases h1 with ⟨k, rfl, rfl⟩ | ⟨k, rfl, rfl⟩ <;> simp) he hs'
  exact OMA.TA.no_regular hG a z ((OMA.TL.sim_iff_estep _ _ _).1 hz)

theorem hatB_append {J I S : Type} (ms : List (Move J I S)) (v w : List I) :
    hatB ms (v ++ w) = hatB ms v ++ hatB ms w := by
  induction v with
  | nil => rfl
  | cons i v ih => simp [hatB, ih]

theorem hatB_flatMap {J I S : Type} (ms : List (Move J I S)) (v : List I) :
    hatB ms v = v.flatMap fun i => rhos ms (fun _ => true) ++ [Lt.b i] := by
  induction v with
  | nil => rfl
  | cons i v ih => simp [hatB, ih]

/-- The coded start word is a primitive recursive function of the coded input. -/
theorem primrec_start {Γ J I S : Type} [Fintype Γ] (ms : List (Move J I S)) (num : Γ → ℕ)
    (hnum : Function.Injective num) (enc : Lt J I S ms.length → ℕ) (tp : Γ → I) (l0 : List J) (s : S) (e : I) :
    ∃ F : List ℕ → List ℕ, Primrec F ∧
      ∀ w : List Γ, F (w.map num) = (cw ms (l0, s, w.map tp ++ [e])).map enc := by
  classical
  let G : ℕ → List ℕ := fun k => if h : ∃ g, num g = k then
    (rhos ms (fun _ => true) ++ [Lt.b (tp h.choose)]).map enc else []
  have hG : ∀ g, G (num g) = (rhos ms (fun _ => true) ++ [Lt.b (tp g)]).map enc := by
    intro g
    have h : ∃ g', num g' = num g := ⟨g, rfl⟩
    have h2 : h.choose = g := hnum h.choose_spec
    simp only [G, dif_pos h, h2]
  obtain ⟨B, hB⟩ : ∃ B, ∀ g, num g < B :=
    ⟨Finset.univ.sup num + 1, fun g => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ g))⟩
  have hT : ∀ g, ((List.range B).map G).getD (num g) [] = G (num g) := by
    intro g
    simp [List.getD, hB g]
  refine ⟨fun l => ((lams ms (fun _ => true) ++ hatA ms l0 ++ [Lt.d s]).map enc) ++
    l.flatMap (fun k => ((List.range B).map G).getD k []) ++
    ((hatB ms [e] ++ rhos ms (fun _ => true)).map enc), ?_, ?_⟩
  · exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _)
      (Primrec.list_flatMap Primrec.id ((Primrec.list_getD []).comp (Primrec.const _) Primrec.snd)))
      (Primrec.const _)
  · intro w
    have : (w.map num).flatMap (fun k => ((List.range B).map G).getD k []) = (hatB ms (w.map tp)).map enc := by
      rw [hatB_flatMap, List.flatMap_map, List.flatMap_map, List.map_flatMap]
      simp only [hT, hG]
    simp only [this, cw, hatB_append, List.map_append, List.append_assoc, List.map_cons, List.cons_append,
      List.map_nil, List.nil_append]

end OMA.TF

open OMA.S_mo_286831 in
/-- Idempotent existence is undecidable for finite tree-like presentations. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286831.main) := by
  classical
  obtain ⟨Γ, Λ, _, _, _, _, M, num, inp, hnum, hcomp, hiff⟩ := OMA.TD.exists_tm0
  obtain ⟨J, I, S, _, _, _, ms, l0, tp, e, s1, s2, hrev, hm⟩ := OMA.TC.exists_machine M
  obtain ⟨n0, R0, enc, htree, henc, hE⟩ := OMA.TE.encode ms
  obtain ⟨F1, hF1, hF1'⟩ := OMA.TF.primrec_start ms num hnum enc tp l0 s1 e
  obtain ⟨F2, hF2, hF2'⟩ := OMA.TF.primrec_start ms num hnum enc tp l0 s2 e
  let U : Nat.Partrec.Code → OMA.T.Word ms := fun c => OMA.T.cw ms (l0, s1, (inp c).map tp ++ [e])
  let V : Nat.Partrec.Code → OMA.T.Word ms := fun c => OMA.T.cw ms (l0, s2, (inp c).map tp ++ [e])
  let P : List ℕ → ℕ × List Rule := fun l =>
    (n0 + (F2 l).length + (F1 l).length + 6, R0 ++ OMA.H9.gadgetRules n0 (F1 l) (F2 l))
  have hP : Primrec P := by
    refine Primrec.pair (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.const n0)
      (Primrec.list_length.comp hF2)) (Primrec.list_length.comp hF1)) (Primrec.const 6)) ?_
    exact Primrec.list_append.comp (Primrec.const R0) (OMA.H9.primrec_gadgetRules.comp
      (Primrec.pair (Primrec.const n0) (Primrec.pair hF1 hF2)))
  have hlet : ∀ (s : S) (w : List I), ∀ a ∈ OMA.T.cw ms (l0, s, w), a ≠ .x ∧ a ≠ .y ∧ a ≠ .s ∧ a ≠ .t := by
    intro s w a ha
    obtain ⟨h1, h2, h3⟩ := OMA.TB.cw_letters ms (l0, s, w) a ha
    refine ⟨h1, h2, ?_, ?_⟩ <;> rintro rfl <;> simp [OMA.T.lsrc, OMA.T.ltgt] at h3
  have hlt : ∀ (s : S) (w : List I), ∀ b ∈ (OMA.T.cw ms (l0, s, w)).map enc, b < n0 := by
    intro s w b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    obtain ⟨h1, h2, h3, h4⟩ := hlet s w a ha
    exact henc a h1 h2 h3 h4
  have hne : ∀ (s : S) (w : List I), OMA.T.cw ms (l0, s, w) ≠ [] := by
    intro s w; simp [OMA.T.cw]
  have hPc : ∀ c, P ((inp c).map num) = (n0 + (V c).length + (U c).length + 6,
      R0 ++ OMA.H9.gadgetRules n0 ((U c).map enc) ((V c).map enc)) := by
    intro c
    simp only [P, hF1', hF2', List.length_map, U, V]
  refine OMA.H3.disproof_of_reduction (fun c => P ((inp c).map num)) (hP.to_comp.comp hcomp) ?_ ?_
  · intro c
    rw [hPc]
    have := OMA.H9.isTreeLike_gadget (U := (U c).map enc) (V := (V c).map enc) htree (hlt _ _) (hlt _ _)
    simpa only [List.length_map] using this
  · intro c
    rw [hPc]
    obtain ⟨h1, h2⟩ := hE (U c) (V c) (hne _ _) (hne _ _) (by
      intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · exact hlet _ _ a ha
      · exact hlet _ _ a ha)
    rw [← hiff c, ← hm (inp c)]
    constructor
    · intro h
      by_contra hn
      obtain ⟨w, hw, hw'⟩ := h2 h
      exact OMA.TF.no_idem ms hrev _ _ hn w hw hw'
    · intro h
      exact h1 ((OMA.TB.meq_cw ms _ _ _ _).2 h)

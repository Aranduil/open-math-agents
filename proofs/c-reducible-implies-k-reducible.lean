import OMAStatements.S_c_reducible_implies_k_reducible

-- Credit: @MonMothma1ABY
/-!
Miller and Nies, Randomness and computability, Question 9.11, first part.

We construct X and Y with X ≤C Y and with arbitrarily large positive differences
K(X restricted to n) - K(Y restricted to n). Each stage appends a block to
equal-length histories A and B of length p. For x of length b and y of length
c = b + 2p + 8, the block has three parts of lengths b+1+c, b, b.

  X     zeros          x       zeros
  Y     unary b, y     zeros   x

At the end of the second part, a prefix-free machine describes the Y prefix
cheaply while the X prefix has high prefix-free complexity. The last part lets
a parser recover the completed X block from Y. During the second part, the
length of a plain description can itself tell the decoder b. The description
contains A, a unary count of the bits of x still missing, and the visible bits
of x. In the last part we need only an extra half bit per copied bit plus a
constant. The counting lemma plain_rich handles the simultaneous lower bounds
on the Y side for every copy length, including zero.

The finite game adapts the group and doubling argument of Bauwens and Shen,
Complexity of complexity and strings with maximal plain and prefix Kolmogorov
complexity, arXiv:1202.6668, Lemma 9. Here the opponent pays with descriptions
of many distinct X prefixes. We allocate binary intervals directly. No coding
theorem or a priori choice of universal machines is assumed.
-/

namespace PlainPrefixSeparation
open OMA.S_c_reducible_implies_k_reducible

abbrev Bits := List Bool
abbrev MachineB := Bits →. Bits
abbrev SeqB := ℕ → Bool

open Encodable
open Nat.Partrec.Code

section Machines
variable {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]

def unpk (β : Type) [Primcodable β] [Inhabited β] (n : ℕ) : β :=
  (decode n).getD default

lemma pk [Inhabited β] (b : β) : unpk β (encode b) = b := by simp [unpk]

lemma pr_unpk [Inhabited β] {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a => unpk β (f a)) :=
  Primrec.option_getD.comp (Primrec.decode.comp hf) (Primrec.const _)

-- A single-valued graph with primitive recursive certificates defines a machine.
lemma make_graph [Inhabited β] [Inhabited γ] (Q : α → β → γ → Prop)
    (hQ : PrimrecPred (fun a : α × β × γ => Q a.1 a.2.1 a.2.2))
    (hu : ∀ a b c d e, Q a b c → Q a d e → b = d) :
    ∃ F : α →. β, Partrec F ∧ ∀ a b, b ∈ F a ↔ ∃ c, Q a b c := by
  classical
  let G (a : α) (n : ℕ) : Option β :=
    if Q a (unpk (β × γ) n).1 (unpk (β × γ) n).2 then some (unpk (β × γ) n).1 else none
  have hG : Primrec₂ G := by
    have h : Primrec (fun a : α × ℕ => unpk (β × γ) a.2) := pr_unpk Primrec.snd
    exact (Primrec.ite (hQ.comp (Primrec.fst.pair h))
      (Primrec.option_some.comp (Primrec.fst.comp h)) (Primrec.const none)).to₂
  have hg : ∀ a b n, b ∈ G a n → ∃ c, Q a b c := by
    intro a b n
    unfold G
    split
    · intro h
      obtain rfl := Option.mem_some_iff.mp h
      exact ⟨_, by assumption⟩
    · simp
  refine ⟨_, Partrec.rfindOpt hG.to_comp, ?_⟩
  intro a b
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec h
    exact hg a b n hn
  · rintro ⟨c,hc⟩
    have hd : (Nat.rfindOpt (G a)).Dom := Nat.rfindOpt_dom.mpr
      ⟨encode (b,c), b, by unfold G; rw [pk, if_pos hc]; rfl⟩
    have hm := Part.get_mem hd
    obtain ⟨n,hn⟩ := Nat.rfindOpt_spec hm
    obtain ⟨d,hd'⟩ := hg _ _ _ hn
    rw [hu _ _ _ _ _ hc hd']
    exact hm

def sim (i : ℕ) (p : Bits) (k : ℕ) := evaln k (unpk Nat.Partrec.Code i) (encode p)

lemma sim_code {M : MachineB} (hM : Partrec M) : ∃ i, (∀ p x, x ∈ M p ↔
    ∃ k, sim i p k = some (encode x)) ∧
    (∀ p k, ¬ (M p).Dom → sim i p k = none) := by
  obtain ⟨c, hc⟩ := exists_code.mp hM
  refine ⟨encode c, ?_, ?_⟩
  case refine_2 =>
    intro p k h
    simp only [sim, pk]
    cases he : evaln k c (encode p) with
    | none => rfl
    | some a =>
      have hm := evaln_sound (show a ∈ evaln k c (encode p) from he)
      rw [hc] at hm
      simp [Part.mem_map_iff] at hm
      obtain ⟨x,hx,-⟩ := hm
      exact False.elim (h (Part.dom_iff_mem.mpr ⟨_,hx⟩))
  intro p x
  simp only [sim, pk]
  change _ ↔ ∃ k, encode x ∈ evaln k c (encode p)
  rw [← evaln_complete, hc]
  simp [Part.mem_map_iff]

lemma pr_sim {i k : α → ℕ} {p : α → Bits} (hi : Primrec i) (hp : Primrec p)
    (hk : Primrec k) : Primrec (fun a => sim (i a) (p a) (k a)) :=
  primrec_evaln.comp ((hk.pair (pr_unpk hi)).pair (Primrec.encode.comp hp))

lemma pr_all {P : α → ℕ → Prop} {n : α → ℕ} (hn : Primrec n)
    (h : PrimrecPred (fun a : α × ℕ => P a.1 a.2)) :
    PrimrecPred fun a => ∀ j < n a, P a j := by
  by_cases ha : Nonempty α
  case neg => exact (Primrec.eq.comp hn hn).of_eq (fun a => (ha ⟨a⟩).elim)
  let _ : Inhabited α := Classical.inhabited_of_nonempty ha
  have hr : PrimrecRel (fun j a => P (unpk α a) j) :=
    h.comp ((pr_unpk Primrec.snd).pair Primrec.fst)
  exact (hr.forall_lt.comp hn Primrec.encode).of_eq fun a => by rw [pk]

def runB (b : Bool) (n : ℕ) : Bits := List.replicate n b

def hdr (n : ℕ) : Bits := runB true n ++ [false]

lemma pr_runB (b : Bool) : Primrec (runB b) := by
  refine ((Primrec.nat_rec (α := ℕ) (Primrec.const ([] : Bits))
    (Primrec.list_cons.comp (Primrec.const b) (Primrec.snd.comp Primrec.snd)).to₂).comp
      Primrec.id Primrec.id).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id, runB, List.replicate_succ] at ih ⊢
    rw [ih]

lemma pr_hdr : Primrec hdr :=
  Primrec.list_append.comp (pr_runB true) (Primrec.const _)

lemma hlen (n : ℕ) : (hdr n).length = n + 1 := by simp [hdr,runB]

lemma hpre {m n : ℕ} {a b : Bits} (h : hdr m ++ a <+: hdr n ++ b) :
    m = n ∧ a <+: b := by
  induction m generalizing n with
  | zero =>
    cases n
    · simpa [hdr,runB,List.cons_prefix_cons] using h
    · simp [hdr,runB,List.replicate_succ,List.cons_prefix_cons] at h
  | succ m ih =>
    cases n with
    | zero => simp [hdr,runB,List.replicate_succ,List.cons_prefix_cons] at h
    | succ n =>
      simpa using ih (n := n) (by simpa [hdr,runB,List.replicate_succ] using h)

lemma heq {m n : ℕ} {a b : Bits} (h : hdr m ++ a = hdr n ++ b) :
    m = n ∧ a = b := by
  have e := (hpre (show hdr m ++ a <+: hdr n ++ b by rw [h])).1
  subst n
  exact ⟨rfl,List.append_cancel_left h⟩

def conflict (p q : Bits) : Prop := p ≠ q ∧ (p <+: q ∨ q <+: p)

lemma pr_conflict {f g : α → Bits} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred (fun a => conflict (f a) (g a)) := by
  simp only [conflict, List.prefix_iff_eq_take]
  exact (Primrec.eq.comp hf hg).not.and
    ((Primrec.eq.comp hf (Primrec.list_take.comp (Primrec.list_length.comp hf) hg)).or
      (Primrec.eq.comp hg (Primrec.list_take.comp (Primrec.list_length.comp hg) hf)))

-- Only retain a halting computation if no earlier conflicting computation was seen.
-- For an already prefix-free machine this leaves every computation intact.
def safeB (i : ℕ) (p : Bits) (k : ℕ) : Prop :=
  ∀ j < encode (p,k), ¬ conflict p (unpk (Bits × ℕ) j).1 ∨
    sim i (unpk (Bits × ℕ) j).1 (unpk (Bits × ℕ) j).2 = none

lemma pr_safeB {i k : α → ℕ} {p : α → Bits} (hi : Primrec i) (hp : Primrec p)
    (hk : Primrec k) : PrimrecPred (fun a => safeB (i a) (p a) (k a)) := by
  have h : Primrec (fun a : α × ℕ => unpk (Bits × ℕ) a.2) := pr_unpk Primrec.snd
  exact pr_all (P := fun a j => ¬ conflict (p a) (unpk (Bits × ℕ) j).1 ∨
    sim (i a) (unpk (Bits × ℕ) j).1 (unpk (Bits × ℕ) j).2 = none)
    (Primrec.encode.comp (hp.pair hk))
    ((pr_conflict (hp.comp Primrec.fst) (Primrec.fst.comp h)).not.or
      (Primrec.eq.comp (pr_sim (hi.comp Primrec.fst) (Primrec.fst.comp h)
        (Primrec.snd.comp h)) (Primrec.const _)))

lemma safe_conf {i k l : ℕ} {p q : Bits} {a b : ℕ}
    (hp : safeB i p k) (hq : safeB i q l)
    (ha : sim i p k = some a) (hb : sim i q l = some b) (h : p <+: q) : p = q := by
  by_contra ne
  rcases lt_trichotomy (encode (p,k)) (encode (q,l)) with h1|h1|h1
  · have hh := hq _ h1
    rw [pk] at hh
    exact hh.elim (fun hn => hn ⟨Ne.symm ne, Or.inr h⟩)
      (fun he => by simp [ha] at he)
  · exact ne (congrArg Prod.fst (Encodable.encode_injective h1))
  · have hh := hp _ h1
    rw [pk] at hh
    exact hh.elim (fun hn => hn ⟨ne, Or.inl h⟩) (fun he => by simp [hb] at he)

def BetterB (U M : MachineB) : Prop :=
  ∃ d : ℕ, ∀ p x, x ∈ M p → ∃ q, x ∈ U q ∧ q.length ≤ p.length + d

lemma universalB (pf : Bool) :
    ∃ U : MachineB, Partrec U ∧ (pf = true → PrefixFree U) ∧
      ∀ M : MachineB, Partrec M → (pf = true → PrefixFree M) → BetterB U M := by
  let Q (w x : Bits) (c : ℕ × Bits × ℕ) : Prop :=
    w = hdr c.1 ++ c.2.1 ∧ sim c.1 c.2.1 c.2.2 = some (encode x) ∧
      (pf = false ∨ safeB c.1 c.2.1 c.2.2)
  have hQ : PrimrecPred fun a : Bits × Bits × ℕ × Bits × ℕ => Q a.1 a.2.1 a.2.2 := by
    have z : Primrec fun a : Bits × Bits × ℕ × Bits × ℕ => a.2.2 :=
      Primrec.snd.comp Primrec.snd
    have i := Primrec.fst.comp z
    have p := Primrec.fst.comp (Primrec.snd.comp z)
    have k := Primrec.snd.comp (Primrec.snd.comp z)
    exact (Primrec.eq.comp Primrec.fst (Primrec.list_append.comp (pr_hdr.comp i) p)).and
      ((Primrec.eq.comp (pr_sim i p k)
        (Primrec.option_some.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))).and
        ((Primrec.eq.comp (Primrec.const pf) (Primrec.const false)).or (pr_safeB i p k)))
  have hu : ∀ a b c d e, Q a b c → Q a d e → b = d := by
    rintro _ b ⟨i,p,k⟩ d ⟨j,q,l⟩ ⟨rfl,hb,-⟩ ⟨he,hd,-⟩
    change hdr i ++ p = hdr j ++ q at he
    obtain ⟨rfl,rfl⟩ := heq he
    exact Encodable.encode_injective (Part.mem_unique
      (evaln_sound (show encode b ∈ sim i p k from hb))
      (evaln_sound (show encode d ∈ sim i p l from hd)))
  obtain ⟨U,hU,hu'⟩ := make_graph Q hQ hu
  refine ⟨U,hU,?_,?_⟩
  · intro ep a b ha hb hab
    obtain ⟨⟨i,p,k⟩,rfl,hv,ha'⟩ := (hu' _ _).mp (Part.get_mem ha)
    obtain ⟨⟨j,q,l⟩,rfl,hw,hb'⟩ := (hu' _ _).mp (Part.get_mem hb)
    change hdr i ++ p <+: hdr j ++ q at hab
    obtain ⟨rfl,h⟩ := hpre hab
    have ex : pf ≠ false := by simp [ep]
    have eq : p = q := safe_conf (ha'.resolve_left ex) (hb'.resolve_left ex) hv hw h
    subst q
    rfl
  · intro M hM hpf
    obtain ⟨i,hi,hnone⟩ := sim_code hM
    refine ⟨(hdr i).length, ?_⟩
    intro p x hx
    obtain ⟨k,hk⟩ := (hi p x).mp hx
    refine ⟨hdr i ++ p,(hu' _ _).mpr ⟨(i,p,k),rfl,hk,?_⟩,
      by simp [Nat.add_comm]⟩
    cases he : pf
    · exact Or.inl rfl
    right
    intro j _
    by_cases h : conflict p (unpk (Bits × ℕ) j).1
    · right
      apply hnone
      intro hd
      have hp := Part.dom_iff_mem.mpr ⟨_,hx⟩
      exact h.1 (h.2.elim (hpf he _ _ hp hd) fun hq => (hpf he _ _ hd hp hq).symm)
    · exact Or.inl h

end Machines

-- Lexicographic enumeration of all binary strings of a given length.
def bl : ℕ → List Bits
  | 0 => [[]]
  | n+1 => (bl n).map (false :: ·) ++ (bl n).map (true :: ·)

def wordsB (n : ℕ) := (bl n).toFinset

lemma bl_size (n : ℕ) : (bl n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bl,ih,pow_succ,Nat.mul_two]

lemma bl_nd (n : ℕ) : (bl n).Nodup := by
  induction n with
  | zero => simp [bl]
  | succ n ih =>
    rw [bl,List.nodup_append]
    exact ⟨ih.map (by simp [Function.Injective]),ih.map (by simp [Function.Injective]),
      by simp⟩

lemma mem_bl {p : Bits} {n : ℕ} : p ∈ bl n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [bl]
  | succ n ih =>
    cases p with
    | nil => simp [bl]
    | cons b p => cases b <;> simp [bl,ih]

lemma mem_words {p : Bits} {n : ℕ} : p ∈ wordsB n ↔ p.length = n := by
  simp [wordsB,mem_bl]

lemma size_words (n : ℕ) : (wordsB n).card = 2^n :=
  (List.toFinset_card_of_nodup (bl_nd _)).trans (bl_size _)

lemma pr_bl : Primrec bl := by
  let h (w : List Bits) := w.map (false :: ·) ++ w.map (true :: ·)
  have hh : Primrec h := Primrec.list_append.comp
    (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂)
    (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂)
  refine ((Primrec.nat_rec (α := ℕ) (Primrec.const ([[]] : List Bits))
    (hh.comp (Primrec.snd.comp Primrec.snd)).to₂).comp Primrec.id Primrec.id).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id] at ih ⊢
    rw [ih]
    rfl

lemma pr_powB : Primrec (fun n : ℕ => 2^n) :=
  (Primrec.list_length.comp pr_bl).of_eq bl_size

def pickB (n i : ℕ) : Bits := (bl n)[i]?.getD []

lemma pr_pickB : Primrec₂ pickB :=
  (Primrec.option_getD.comp (Primrec.list_getElem?.comp (pr_bl.comp Primrec.fst) Primrec.snd)
    (Primrec.const [])).to₂

lemma pick_len {i n : ℕ} (hi : i < 2^n) : (pickB n i).length = n := by
  rw [pickB,List.getElem?_eq_getElem (by simpa [bl_size] using hi)]
  exact mem_bl.mp (List.getElem_mem _)

lemma pick_ex {p : Bits} {n : ℕ} (hp : p.length = n) : ∃ i < 2^n, pickB n i = p := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (mem_bl.mpr hp)
  exact ⟨i, by simpa [bl_size] using hi, by rw [pickB,List.getElem?_eq_getElem hi]; rfl⟩

def rankB : Bits → ℕ
  | [] => 0
  | b::p => (if b then 2^p.length else 0) + rankB p

lemma rank_lt (p : Bits) : rankB p < 2^p.length := by
  induction p with
  | nil => decide
  | cons b p ih =>
    cases b <;> simp [rankB,pow_succ] <;> omega

lemma rank_app (p q : Bits) : rankB (p ++ q) = rankB p * 2^q.length + rankB q := by
  induction p with
  | nil => simp [rankB]
  | cons b p ih =>
    cases b <;> simp [rankB,ih,pow_add]
    ring

lemma rank_pick {n i : ℕ} (hi : i < 2^n) : rankB (pickB n i) = i := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i
    rfl
  | succ n ih =>
    rw [pow_succ] at hi
    by_cases he : i < 2^n
    · have hi' : i < (bl n).length := by rwa [bl_size]
      rw [pickB,bl,List.getElem?_append_left (by simpa using hi'),List.getElem?_map,
        List.getElem?_eq_getElem hi']
      have hv := ih he
      rw [pickB,List.getElem?_eq_getElem hi'] at hv
      simpa [rankB] using hv
    · have hi' : i-2^n < (bl n).length := by rw [bl_size]; omega
      have hv := ih (i := i-2^n) (by omega)
      have hm := pick_len (n := n) (i := i-2^n) (by omega)
      rw [pickB,List.getElem?_eq_getElem hi'] at hv hm
      rw [pickB,bl,List.getElem?_append_right (by simp [bl_size]; omega),List.length_map,
        bl_size,List.getElem?_map,List.getElem?_eq_getElem hi']
      simp only [Option.map_some,Option.getD_some,rankB,if_true] at hv hm ⊢
      rw [hm,hv]
      omega

def cheapB (M : MachineB) (k : ℕ) (x : Bits) := ∃ p, x ∈ M p ∧ p.length < k

def csize (p b : ℕ) := 8 + (b + 2*p)
def gapB (p b : ℕ) := b + 1 + csize p b
def xmB (A : Bits) (b : ℕ) (x : Bits) := A ++ runB false (gapB A.length b) ++ x
def xeB (A : Bits) (b : ℕ) (x : Bits) := xmB A b x ++ runB false b
def yfB (B : Bits) (b : ℕ) (y : Bits) := B ++ hdr b ++ y
def yeB (B : Bits) (b : ℕ) (y v : Bits) := yfB B b y ++ runB false b ++ v

-- A loss is a short plain program at any point during the copy, including its start.
def lowB (P : MachineB) (B : Bits) (b : ℕ) (y x : Bits) :=
  ∃ s < b+1, cheapB P (b + 2*B.length + s/2) (yeB B b y (x.take s))

lemma run_len (a : Bool) (b : ℕ) : (runB a b).length = b := List.length_replicate

lemma fix_split {a b c d : Bits} (e : a ++ b = c ++ d) (h : a.length = c.length) :
    a = c ∧ b = d := by
  have he := congrArg (List.take a.length) e
  simp only [List.take_left] at he
  rw [h, List.take_left] at he
  subst c
  exact ⟨rfl, List.append_cancel_left e⟩

lemma ye_inj {B y z v w : Bits} {b : ℕ} (h : y.length = z.length)
    (e : yeB B b y v = yeB B b z w) : y = z ∧ v = w := by
  unfold yeB yfB at e
  obtain ⟨e1,rfl⟩ := fix_split e (by simp [h])
  exact ⟨List.append_cancel_left (List.append_cancel_right e1),rfl⟩

lemma xm_inj {A x z : Bits} {b k : ℕ} (hx : x.length = b) (hz : z.length = k)
    (e : xmB A b x = xmB A k z) : b = k ∧ x = z := by
  have hl := congrArg List.length e
  simp only [xmB, List.length_append, run_len, gapB, csize, hx, hz] at hl
  have hb : b = k := by omega
  rw [← hb] at e ⊢
  exact ⟨rfl,List.append_cancel_left e⟩

noncomputable section
open scoped Classical
open Finset

lemma finite_bound {α β : Type} {s : Finset α} {t : Finset β} {R : α → β → Prop}
    (hex : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (hi : ∀ a ∈ s, ∀ c ∈ s, ∀ b, R a b → R c b → a = c) : s.card ≤ t.card := by
  choose f hf hg using hex
  let F : s → t := fun x => ⟨f x x.property, hf x x.property⟩
  apply card_le_card_of_injective (f := F)
  intro a c h
  have e : f a a.property = f c c.property := congrArg Subtype.val h
  apply Subtype.ext
  exact hi _ a.property _ c.property _ (hg _ a.property) (e.symm ▸ hg _ c.property)

def smallB (k : ℕ) := (range k).biUnion wordsB

lemma mem_small {k : ℕ} {q : Bits} : q ∈ smallB k ↔ q.length < k := by
  simp [smallB,mem_words]

lemma size_small (k : ℕ) : (smallB k).card ≤ 2^k := by
  refine card_biUnion_le.trans ?_
  simp only [size_words]
  induction k with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

def lose (P : MachineB) (B : Bits) (b s : ℕ) : Finset (Bits × Bits) :=
  ((wordsB (csize B.length b)) ×ˢ (wordsB b)).filter fun z =>
    cheapB P (b+2*B.length+s/2) (yeB B b z.1 (z.2.take s))

-- At copy length s, a short program together with the remaining b-s bits
-- determines the entire pair. Sum the resulting bounds over s.
lemma lose_le (P : MachineB) (B : Bits) (b s : ℕ) :
    (lose P B b s).card ≤ 2^(b+2*B.length+s/2) * 2^(b-s) := by
  let t := (smallB (b+2*B.length+s/2)) ×ˢ (wordsB (b-s))
  have ht : t.card ≤ 2^(b+2*B.length+s/2) * 2^(b-s) := by
    rw [card_product,size_words]
    exact Nat.mul_le_mul_right _ (size_small _)
  refine le_trans (finite_bound (s := lose P B b s) (t := t) (R := fun a q =>
    yeB B b a.1 (a.2.take s) ∈ P q.1 ∧ a.2.drop s = q.2) ?_ ?_) ht
  · rintro ⟨y,x⟩ ha
    unfold lose at ha
    obtain ⟨hh,p,hp,hpl⟩ := Finset.mem_filter.mp ha
    have hx : x.length = b := mem_words.mp (Finset.mem_product.mp hh).2
    refine ⟨(p,x.drop s), ?_, hp,rfl⟩
    exact Finset.mem_product.mpr ⟨mem_small.mpr hpl, mem_words.mpr (by simp [hx])⟩
  · rintro ⟨y,x⟩ ha ⟨z,w⟩ hc q ⟨hp,hx⟩ ⟨hp',hw⟩
    simp only [lose,mem_filter,mem_product,mem_words] at ha hc
    have hy := ha.1.1
    have hz := hc.1.1
    change yeB B b y (x.take s) ∈ P q.1 at hp
    change yeB B b z (w.take s) ∈ P q.1 at hp'
    obtain ⟨e1,e2⟩ := ye_inj (hy.trans hz.symm) (Part.mem_unique hp hp')
    have e3 : x.drop s = w.drop s := hx.trans hw.symm
    exact Prod.ext e1 (by
      change x = w
      conv_lhs => rw [← List.take_append_drop s x]
      rw [e2,e3,List.take_append_drop])

lemma cost_sum (b : ℕ) :
    ∑ s ∈ range (b+1), 2^(s/2) * 2^(b-s) ≤ 4*2^b := by
  induction b using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more b ih _ =>
    rw [sum_range_succ',sum_range_succ']
    have hs : ∑ s ∈ range (b+1), 2^((s+1+1)/2) * 2^(b+2-(s+1+1)) =
        2 * ∑ s ∈ range (b+1), 2^(s/2) * 2^(b-s) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [show (s+1+1)/2 = s/2+1 by omega, show b+2-(s+1+1) = b-s by omega,
        pow_succ]
      ring
    rw [hs]
    simp only [Nat.sub_zero,show b+2-1 = b+1 by omega,
      show 1/2 = (0:ℕ) by decide, pow_zero,one_mul,pow_succ]
    omega

lemma plain_rich (P : MachineB) (B : Bits) (b : ℕ) :
    ∃ y : Bits, y.length = csize B.length b ∧
      2 * ((wordsB b).filter (lowB P B b y)).card < 2^b := by
  let bad (y : Bits) := (wordsB b).filter (lowB P B b y)
  let Y := wordsB (csize B.length b)
  by_contra! h
  have hl : 2^(csize B.length b) * 2^b ≤ 2 * ∑ y ∈ Y, (bad y).card := by
    rw [mul_sum,← size_words (csize B.length b),← smul_eq_mul,← sum_const]
    exact sum_le_sum (fun y hy => h y (mem_words.mp hy))
  have hu : ∑ y ∈ Y, (bad y).card ≤ 2^(b+2*B.length) * (4*2^b) := by
    rw [← card_sigma]
    let U := (range (b+1)).biUnion (lose P B b)
    have hj : (Y.sigma bad).card ≤ U.card := by
      apply card_le_card_of_injOn (fun a => (a.1,a.2))
      · intro a ha
        change a ∈ Y.sigma bad at ha
        change (a.1,a.2) ∈ U
        simp only [Y, bad, mem_sigma, mem_filter, lowB] at ha
        obtain ⟨hy,hx,s,hs,hh⟩ := ha
        simp only [U,mem_biUnion,mem_range,lose,mem_filter,mem_product]
        exact ⟨s,hs,⟨hy,hx⟩,hh⟩
      · intro a _ b _ e
        cases a; cases b
        simp only [Prod.mk.injEq] at e
        rw [e.1,e.2]
    refine hj.trans (card_biUnion_le.trans ?_)
    refine le_trans ?_ (Nat.mul_le_mul_left _ (cost_sum b))
    rw [mul_sum]
    apply sum_le_sum
    intro s _
    have hh := lose_le P B b s
    rw [pow_add 2 (b + 2*B.length),mul_assoc] at hh
    exact hh
  have hp : 0 < 2^(b+2*B.length) * 2^b := by positivity
  unfold csize at hl
  rw [Nat.add_comm 8, pow_add _ _ 8] at hl
  have hl' := hl.trans (Nat.mul_le_mul_left 2 hu)
  rw [show 2^(b+2*B.length)*2^8*2^b = 256*(2^(b+2*B.length)*2^b) by ring,
      show 2*(2^(b+2*B.length)*(4*2^b)) = 8*(2^(b+2*B.length)*2^b) by ring] at hl'
  omega

section Effective
variable {α : Type} [Primcodable α]

lemma pr_ex {P : α → ℕ → Prop} {n : α → ℕ} (hn : Primrec n)
    (h : PrimrecPred (fun a : α × ℕ => P a.1 a.2)) :
    PrimrecPred fun a => ∃ j < n a, P a j := by
  refine (pr_all (P := fun a j => ¬ P a j) hn h.not).not.of_eq ?_
  intro a
  push Not
  rfl

lemma pr_count {P : α → Bits → Prop} {n : α → ℕ} (hn : Primrec n)
    (h : PrimrecPred (fun a : α × Bits => P a.1 a.2)) :
    Primrec fun a => ((wordsB (n a)).filter (P a)).card := by
  let g (a : α) (p : Bits × List Bits) := if P a p.1 then p.1 :: p.2 else p.2
  have hg : Primrec₂ g := by
    have ht : Primrec fun q : α × Bits × List Bits => q.2.1 := Primrec.fst.comp Primrec.snd
    have hl : Primrec fun q : α × Bits × List Bits => q.2.2 := Primrec.snd.comp Primrec.snd
    exact (Primrec.ite (h.comp (Primrec.fst.pair ht)) (Primrec.list_cons.comp ht hl) hl).to₂
  refine (Primrec.list_length.comp (Primrec.list_foldr (pr_bl.comp hn)
    (Primrec.const ([] : List Bits)) hg)).of_eq ?_
  intro a
  let f (x : Bits) := decide (P a x)
  have hh (l : List Bits) : l.foldr (fun x s => g a (x,s)) [] = l.filter f := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [List.filter_cons, ih,g,f]
  have he : (wordsB (n a)).filter (P a) = ((bl (n a)).filter f).toFinset := by
    ext x
    simp [wordsB,f]
  rw [hh,he,List.toFinset_card_of_nodup ((bl_nd _).filter _)]

def hitB (i k : ℕ) (x : Bits) (d : ℕ) : Prop :=
  ∃ j < k, sim i (unpk Bits j) k = some (encode x) ∧ (unpk Bits j).length < d

lemma pr_hit {k d : α → ℕ} {x : α → Bits} (i : ℕ) (hk : Primrec k) (hx : Primrec x)
    (hd : Primrec d) : PrimrecPred (fun a => hitB i (k a) (x a) (d a)) := by
  have hp : Primrec fun a : α × ℕ => unpk Bits a.2 := pr_unpk Primrec.snd
  unfold hitB
  apply pr_ex hk
  exact (Primrec.eq.comp (pr_sim (Primrec.const i) hp (hk.comp Primrec.fst))
    (Primrec.option_some.comp (Primrec.encode.comp (hx.comp Primrec.fst)))).and
      (Primrec.nat_lt.comp (Primrec.list_length.comp hp) (hd.comp Primrec.fst))

def CodesB (i : ℕ) (M : MachineB) : Prop :=
  ∀ p x, x ∈ M p ↔ ∃ k, sim i p k = some (encode x)

lemma hit_ok {i k d : ℕ} {M : MachineB} {x : Bits} (hi : CodesB i M)
    (h : hitB i k x d) : cheapB M d x := by
  obtain ⟨j,-,he,hl⟩ := h
  exact ⟨_,(hi _ _).mpr ⟨k,he⟩,hl⟩

open Filter

lemma hit_later {i d : ℕ} {M : MachineB} {x : Bits} (hi : CodesB i M)
    (h : cheapB M d x) : ∀ᶠ k in atTop, hitB i k x d := by
  obtain ⟨p,hp,hl⟩ := h
  obtain ⟨k,hk⟩ := (hi _ _).mp hp
  filter_upwards [eventually_ge_atTop k, eventually_gt_atTop (encode p)] with t ht he
  refine ⟨_,he,?_⟩
  rw [pk]
  exact ⟨evaln_mono ht (show encode x ∈ sim i p k from hk),hl⟩

-- For fixed n, each row t has width b = 12 + 2n + t. Split y into a group
-- index of r bits and a free suffix of t bits. There are L = 2^r groups.
def bLen (n t : ℕ) := 12 + (2*n+t)
def rLen (B : Bits) (n : ℕ) := 20 + (2*n+2*B.length)
def levels (B : Bits) (n : ℕ) := 2^rLen B n

lemma brLen (B : Bits) (n t : ℕ) :
    csize B.length (bLen n t) = rLen B n + t := by unfold csize rLen bLen; omega

def seenLow (i k : ℕ) (B : Bits) (b : ℕ) (y x : Bits) :=
  ∃ s < b+1, hitB i k (yeB B b y (x.take s)) (b + 2*B.length + s/2)

lemma pr_ye (B : Bits) {b : α → ℕ} {y v : α → Bits}
    (hb : Primrec b) (hy : Primrec y) (hv : Primrec v) :
    Primrec (fun a => yeB B (b a) (y a) (v a)) :=
  Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const B)
      (pr_hdr.comp hb)) hy) ((pr_runB false).comp hb)) hv

lemma pr_xm (A : Bits) {b : α → ℕ} {x : α → Bits} (hb : Primrec b) (hx : Primrec x) :
    Primrec (fun a => xmB A (b a) (x a)) :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const A)
    ((pr_runB false).comp (Primrec.nat_add.comp (Primrec.succ.comp hb)
      (Primrec.nat_add.comp (Primrec.const 8)
        (Primrec.nat_add.comp hb (Primrec.const (2*A.length))))))) hx

lemma pr_low (i : ℕ) (B : Bits) {k b : α → ℕ} {y x : α → Bits}
    (hk : Primrec k) (hb : Primrec b) (hy : Primrec y) (hx : Primrec x) :
    PrimrecPred (fun a => seenLow i (k a) B (b a) (y a) (x a)) := by
  unfold seenLow
  apply pr_ex (Primrec.succ.comp hb)
  exact pr_hit i (hk.comp Primrec.fst) (pr_ye B (hb.comp Primrec.fst)
    (hy.comp Primrec.fst) (Primrec.list_take.comp Primrec.snd (hx.comp Primrec.fst)))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (hb.comp Primrec.fst) (Primrec.const _))
      (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)))

-- A state stores row t, group g, and cursor u. Wait for evidence for each pair
-- of either a plain loss or a short prefix-free description of the X midpoint.
-- If half the X strings have such descriptions, advance to the next row.
-- Otherwise this group has no good payload and we double the allocation.
abbrev BState := ℕ × ℕ × ℕ

def limB (B : Bits) (n t g : ℕ) := bLen n t + levels B n - g - 4

def readyB (i j : ℕ) (A B : Bits) (n k t g : ℕ) :=
  ∀ z < 2^t, ∀ x < 2^bLen n t,
    seenLow i k B (bLen n t) (pickB (rLen B n) g ++ pickB t z) (pickB (bLen n t) x) ∨
    hitB j k (xmB A (bLen n t) (pickB (bLen n t) x)) (limB B n t g)

def paysB (j : ℕ) (A B : Bits) (n k t g : ℕ) :=
  2^bLen n t ≤ 2 * ((wordsB (bLen n t)).filter fun x =>
    hitB j k (xmB A (bLen n t) x) (limB B n t g)).card

def stepB (i j : ℕ) (A B : Bits) (n k : ℕ) (s : BState) : BState :=
  if readyB i j A B n k s.1 s.2.1 then
    if paysB j A B n k s.1 s.2.1 then
      (s.1+1,0,s.2.2+2*2^s.2.1)
    else (s.1,s.2.1+1,s.2.2+2*2^s.2.1)
  else s

def walkB (i j : ℕ) (A B : Bits) (n : ℕ) : ℕ → BState
  | 0 => (0,0,0)
  | k+1 => stepB i j A B n k (walkB i j A B n k)

lemma pr_bLen {n t : α → ℕ} (hn : Primrec n) (ht : Primrec t) :
    Primrec fun a => bLen (n a) (t a) :=
  Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const _) hn) ht)

lemma pr_rLen (B : Bits) {n : α → ℕ} (hn : Primrec n) :
    Primrec fun a => rLen B (n a) :=
  Primrec.nat_add.comp (Primrec.const _) (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const _) hn) (Primrec.const _))

lemma pr_lim (B : Bits) {n t g : α → ℕ} (hn : Primrec n) (ht : Primrec t) (hg : Primrec g) :
    Primrec fun a => limB B (n a) (t a) (g a) :=
  Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.nat_add.comp
    (pr_bLen hn ht) (pr_powB.comp (pr_rLen B hn))) hg) (Primrec.const _)

lemma pr_ready (i j : ℕ) (A B : Bits) {n k t g : α → ℕ}
    (hn : Primrec n) (hk : Primrec k) (ht : Primrec t) (hg : Primrec g) :
    PrimrecPred fun a => readyB i j A B (n a) (k a) (t a) (g a) := by
  have hb := pr_bLen hn ht
  unfold readyB
  apply pr_all (pr_powB.comp ht)
  apply pr_all ((pr_powB.comp hb).comp Primrec.fst)
  have f : Primrec fun a : (α × ℕ) × ℕ => a.1.1 := Primrec.fst.comp Primrec.fst
  have x := pr_pickB.comp (hb.comp f) (show Primrec (@Prod.snd (α × ℕ) ℕ) from Primrec.snd)
  exact (pr_low i B (hk.comp f) (hb.comp f)
    (Primrec.list_append.comp ((pr_pickB.comp (pr_rLen B hn) hg).comp f)
      (pr_pickB.comp (ht.comp f) (Primrec.snd.comp Primrec.fst))) x).or
    (pr_hit j (hk.comp f) (pr_xm A (hb.comp f) x) ((pr_lim B hn ht hg).comp f))

lemma pr_pays (j : ℕ) (A B : Bits) {n k t g : α → ℕ}
    (hn : Primrec n) (hk : Primrec k) (ht : Primrec t) (hg : Primrec g) :
    PrimrecPred fun a => paysB j A B (n a) (k a) (t a) (g a) := by
  have hb := pr_bLen hn ht
  unfold paysB
  apply Primrec.nat_le.comp (pr_powB.comp hb)
  apply Primrec.nat_mul.comp (Primrec.const 2)
  apply pr_count hb
  exact pr_hit j (hk.comp Primrec.fst) (pr_xm A (hb.comp Primrec.fst) Primrec.snd)
    ((pr_lim B hn ht hg).comp Primrec.fst)

lemma pr_walk (i j : ℕ) (A B : Bits) : Primrec₂ (walkB i j A B) := by
  have h : Primrec₂ (fun (n : ℕ) (p : ℕ × BState) => stepB i j A B n p.1 p.2) := by
    have hs : Primrec fun a : ℕ × ℕ × BState => a.2.2 := Primrec.snd.comp Primrec.snd
    have hk : Primrec fun a : ℕ × ℕ × BState => a.2.1 := Primrec.fst.comp Primrec.snd
    have ht := Primrec.fst.comp hs
    have hg := Primrec.fst.comp (Primrec.snd.comp hs)
    have hu := Primrec.nat_add.comp (Primrec.snd.comp (Primrec.snd.comp hs))
      (Primrec.nat_mul.comp (Primrec.const 2) (pr_powB.comp hg))
    exact (Primrec.ite (pr_ready i j A B Primrec.fst hk ht hg)
      (Primrec.ite (pr_pays j A B Primrec.fst hk ht hg)
        ((Primrec.succ.comp ht).pair ((Primrec.const 0).pair hu))
        (ht.pair ((Primrec.succ.comp hg).pair hu))) hs).to₂
  refine (Primrec.nat_rec (Primrec.const (0,0,0)) h).of_eq ?_
  intro n k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [walkB]
    rw [ih]

end Effective

-- A group gets an aligned interval of size 2^g inside the next 2 times 2^g
-- positions. Its address uses L+2-g bits. Different states use disjoint intervals.
def slotB (L g u : ℕ) := pickB (L+2-g) (u / 2^g + 1)

def fitsB (L g u : ℕ) : Prop := g < L ∧ u + 2*2^g ≤ 2^(L+2)

lemma slot_lt {L g u : ℕ} (hf : fitsB L g u) : u / 2^g + 1 < 2^(L+2-g) := by
  have h := Nat.div_mul_le_self u (2^g)
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^g))
  rw [← pow_add, Nat.sub_add_cancel (show g ≤ L+2 from by have := hf.1; omega),
    Nat.add_mul,one_mul]
  have := hf.2
  have : 0 < 2^g := by positivity
  omega

lemma slot_len {L g u : ℕ} (hf : fitsB L g u) :
    (slotB L g u).length = L+2-g := pick_len (slot_lt hf)

lemma slot_window {L g u : ℕ} {w : Bits} (hf : fitsB L g u)
    (hp : slotB L g u <+: w) (hw : w.length = L+2) :
    u ≤ rankB w ∧ rankB w < u + 2*2^g := by
  obtain ⟨z,rfl⟩ := hp
  rw [List.length_append,slot_len hf] at hw
  have hz : z.length = g := by have := hf.1; omega
  rw [rank_app, hz,slotB,rank_pick (slot_lt hf),Nat.add_mul,one_mul]
  have h := Nat.div_mul_le_self u (2^g)
  have he := Nat.mod_add_div u (2^g)
  rw [Nat.mul_comm (2^g)] at he
  have hm := Nat.mod_lt u (show 0 < 2^g by positivity)
  have hq := rank_lt z
  rw [hz] at hq
  omega

lemma slot_sep {L g u h v : ℕ} (ha : fitsB L g u) (hb : fitsB L h v)
    (hu : u + 2*2^g ≤ v) {p : Bits} (hp : slotB L g u <+: p)
    (hq : slotB L h v <+: p) : False := by
  let w := (p ++ runB false (L+2)).take (L+2)
  have hw : w.length = L+2 := by simp [w,run_len]
  have he : w <+: p ++ runB false (L+2) := List.take_prefix _ _
  have h₁ := slot_window ha (List.prefix_of_prefix_length_le
    (hp.trans (List.prefix_append _ _)) he (by rw [hw,slot_len ha]; omega)) hw
  have h₂ := slot_window hb (List.prefix_of_prefix_length_le
    (hq.trans (List.prefix_append _ _)) he (by rw [hw,slot_len hb]; omega)) hw
  omega

lemma walk_mono (i j : ℕ) (A B : Bits) (n : ℕ) {k l : ℕ} (hkl : k ≤ l) :
    walkB i j A B n k = walkB i j A B n l ∨
    (walkB i j A B n k).2.2 + 2 * 2^(walkB i j A B n k).2.1 ≤
      (walkB i j A B n l).2.2 := by
  induction l, hkl using Nat.le_induction with
  | base => exact Or.inl rfl
  | succ l _ ih =>
    rw [walkB,stepB]
    split
    · right
      rcases ih with e|h
      · rw [e]
        split <;> exact le_rfl
      · apply h.trans
        split <;> exact Nat.le_add_right _ _
    · exact ih

def inB (B : Bits) (n : ℕ) (s : BState) (z : Bits) :=
  hdr n ++ (slotB (levels B n) s.2.1 s.2.2 ++ z)

def outB (B : Bits) (n : ℕ) (s : BState) (z : Bits) :=
  yeB B (bLen n s.1) (pickB (rLen B n) s.2.1 ++ z) []

def graphB (i j : ℕ) (A B : Bits) (p x : Bits) (q : ℕ × ℕ × Bits) : Prop :=
  let s := walkB i j A B q.1 q.2.1
  fitsB (levels B q.1) s.2.1 s.2.2 ∧ q.2.2.length = s.1 ∧
    p = inB B q.1 s q.2.2 ∧ x = outB B q.1 s q.2.2

lemma graph_pr (i j : ℕ) (A B : Bits) :
    PrimrecPred fun a : Bits × Bits × ℕ × ℕ × Bits => graphB i j A B a.1 a.2.1 a.2.2 := by
  have hc : Primrec fun a : Bits × Bits × ℕ × ℕ × Bits => a.2.2 := Primrec.snd.comp Primrec.snd
  have hn := Primrec.fst.comp hc
  have hz := Primrec.snd.comp (Primrec.snd.comp hc)
  have hs := (pr_walk i j A B).comp hn (Primrec.fst.comp (Primrec.snd.comp hc))
  have ht := Primrec.fst.comp hs
  have hg := Primrec.fst.comp (Primrec.snd.comp hs)
  have hu := Primrec.snd.comp (Primrec.snd.comp hs)
  have hL := pr_powB.comp (pr_rLen B hn)
  have hL' := Primrec.nat_add.comp hL (Primrec.const 2)
  have hw := pr_powB.comp hg
  have hp := pr_pickB.comp (Primrec.nat_sub.comp hL' hg)
    (Primrec.succ.comp (Primrec.nat_div.comp hu hw))
  exact ((Primrec.nat_lt.comp hg hL).and
    (Primrec.nat_le.comp (Primrec.nat_add.comp hu (Primrec.nat_mul.comp (Primrec.const 2) hw))
      (pr_powB.comp hL'))).and ((Primrec.eq.comp (Primrec.list_length.comp hz) ht).and
    ((Primrec.eq.comp Primrec.fst (Primrec.list_append.comp (pr_hdr.comp hn)
      (Primrec.list_append.comp hp hz))).and
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
      (pr_ye B (pr_bLen hn ht) (Primrec.list_append.comp
        (pr_pickB.comp (pr_rLen B hn) hg) hz) (Primrec.const [])))))

lemma graph_sep {i j : ℕ} {A B p q x y : Bits} {c d : ℕ × ℕ × Bits}
    (h₁ : graphB i j A B p x c) (h₂ : graphB i j A B q y d)
    (hp : p <+: q) : p = q ∧ x = y := by
  rcases c with ⟨n,k,z⟩
  rcases d with ⟨m,l,w⟩
  simp only [graphB] at h₁ h₂
  obtain ⟨ha,hz,rfl,rfl⟩ := h₁
  obtain ⟨hb,hw,rfl,rfl⟩ := h₂
  unfold inB at hp
  obtain ⟨rfl,hp⟩ := hpre hp
  have he : walkB i j A B n k = walkB i j A B n l := by
    rcases le_total k l with h|h
    · exact (walk_mono i j A B n h).resolve_right fun h' =>
        slot_sep ha hb h' ((List.prefix_append _ _).trans hp) (List.prefix_append _ _)
    · exact ((walk_mono i j A B n h).resolve_right fun h' =>
        slot_sep hb ha h' (List.prefix_append _ _) ((List.prefix_append _ _).trans hp)).symm
  rw [he] at hp hz ⊢
  have hzw : z = w := ((List.prefix_append_right_inj _).mp hp).eq_of_length (hz.trans hw.symm)
  rw [hzw]
  exact ⟨rfl,rfl⟩

lemma exists_game (i j : ℕ) (A B : Bits) :
    ∃ V : MachineB, Partrec V ∧ PrefixFree V ∧ ∀ n k z,
      let s := walkB i j A B n k
      fitsB (levels B n) s.2.1 s.2.2 → z.length = s.1 →
        outB B n s z ∈ V (inB B n s z) := by
  obtain ⟨V,hV,hs⟩ := make_graph (graphB i j A B) (graph_pr i j A B)
    (fun _ _ _ _ _ h h' => (graph_sep h h' (List.prefix_refl _)).2)
  refine ⟨V,hV,?_,fun n k z hf hz => (hs _ _).mpr ⟨(n,k,z),hf,hz,rfl,rfl⟩⟩
  intro p q hp hq he
  obtain ⟨a,ha⟩ := (hs _ _).mp (Part.get_mem hp)
  obtain ⟨b,hb⟩ := (hs _ _).mp (Part.get_mem hq)
  exact (graph_sep ha hb he).1

-- Measure the Kraft cost at a common depth T by counting extensions of
-- programs. Distinct rows give distinct output lengths and disjoint cones.
def spentB (K : MachineB) (A : Bits) (b T : ℕ) :=
  (wordsB T).filter fun w =>
    ∃ a < b, ∃ x : Bits, x.length = a ∧ ∃ p, p <+: w ∧ xmB A a x ∈ K p

lemma pf_out {K : MachineB} (hf : PrefixFree K) {w p q x y : Bits}
    (hp : p <+: w) (hq : q <+: w) (hx : x ∈ K p) (hy : y ∈ K q) : x = y := by
  have hd := Part.dom_iff_mem.mpr ⟨_,hx⟩
  have he := Part.dom_iff_mem.mpr ⟨_,hy⟩
  have h : p = q := by
    rcases le_total p.length q.length with h|h
    · exact hf p q hd he (List.prefix_of_prefix_length_le hp hq h)
    · exact (hf q p he hd (List.prefix_of_prefix_length_le hq hp h)).symm
  subst q
  exact Part.mem_unique hx hy

lemma spend_count {K : MachineB} {A : Bits} (hf : PrefixFree K)
    (X : Finset Bits) {b d T : ℕ} (hd : d ≤ T)
    (hx : ∀ x ∈ X, x.length = b ∧ cheapB K d (xmB A b x)) :
    (spentB K A b T).card + X.card * 2^(T-d) ≤ (spentB K A (b+1) T).card := by
  have hs : spentB K A b T ⊆ spentB K A (b+1) T := by
    intro w hw
    unfold spentB at hw ⊢
    obtain ⟨hl,a,ha,hr⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hl,a,Nat.lt_succ_of_lt ha,hr⟩
  suffices h : (X ×ˢ wordsB (T-d)).card ≤ (spentB K A (b+1) T \ spentB K A b T).card by
    rw [card_product,size_words,card_sdiff_of_subset hs] at h
    have := card_le_card hs
    omega
  refine finite_bound (R := fun q w =>
    (∃ p, p <+: w ∧ xmB A b q.1 ∈ K p) ∧ w.drop d = q.2) ?_ ?_
  · rintro ⟨x,z⟩ h
    obtain ⟨ha,hz⟩ := mem_product.mp h
    obtain ⟨hle,p,hp,hpl⟩ := hx x ha
    let v := p ++ runB false (d-p.length)
    have hv : v.length = d := by simp only [v,List.length_append,run_len]; omega
    have hw : p <+: v ++ z :=
      (List.prefix_append _ _).trans (List.prefix_append _ _)
    refine ⟨v ++ z,mem_sdiff.mpr ⟨?_,?_⟩,⟨p,hw,hp⟩,?_⟩
    · have hz' : z.length = T-d := mem_words.mp hz
      unfold spentB
      refine mem_filter.mpr ⟨mem_words.mpr ?_, b,Nat.lt_succ_self _,x,hle,p,hw,hp⟩
      rw [List.length_append,hv,hz']; omega
    · intro ho
      unfold spentB at ho
      obtain ⟨-,a,ha',u,hu,q,hq,hout⟩ := mem_filter.mp ho
      have h₁ := (xm_inj hu hle (pf_out hf hq hw hout hp)).1
      omega
    · change (v ++ z).drop d = z
      rw [← hv,List.drop_left]
  · rintro ⟨x,z⟩ h ⟨y,v⟩ h' w ⟨⟨p,hp,he⟩,hz⟩ ⟨⟨q,hq,he'⟩,hv⟩
    have hx' := (hx x (mem_product.mp h).1).1
    have hy' := (hx y (mem_product.mp h').1).1
    exact Prod.ext (xm_inj hx' hy' (pf_out hf hp hq he he')).2 (hz.symm.trans hv)

lemma pay_le {K : MachineB} (hf : PrefixFree K) {j : ℕ} (hj : CodesB j K)
    {A B : Bits} {n k t g T : ℕ} (hg : g < levels B n) (ht : bLen n t + levels B n ≤ T)
    (hp : paysB j A B n k t g) :
    (spentB K A (bLen n t) T).card + (4 * 2^g) * 2^(T-levels B n) ≤
      (spentB K A (bLen n t + 1) T).card := by
  let X := (wordsB (bLen n t)).filter fun x =>
    hitB j k (xmB A (bLen n t) x) (limB B n t g)
  change 2^bLen n t ≤ 2 * X.card at hp
  have hb : 12 ≤ bLen n t := by unfold bLen; omega
  have hle : limB B n t g ≤ T := by unfold limB; omega
  have hs := spend_count (A := A) (b := bLen n t) hf X hle (by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact ⟨mem_words.mp hx,hit_ok hj he⟩)
  refine le_trans (Nat.add_le_add_left ?_ _) hs
  have h1 := Nat.mul_le_mul_right (2^(T-limB B n t g)) hp
  rw [← pow_add, show bLen n t + (T-limB B n t g) = g + (T-levels B n) + 4 by
    unfold limB; omega, pow_add _ _ 4, pow_add, mul_assoc 2 X.card] at h1
  rw [mul_assoc]
  omega

-- Earlier paid rows, plus a geometric allowance for the current row, cover
-- the cursor. Quantifying over T avoids any infinite sums.
def bankB (K : MachineB) (A B : Bits) (n : ℕ) (s : BState) :=
  ∀ T, bLen n s.1 + levels B n ≤ T →
    s.2.2 * 2^(T-levels B n) ≤ (spentB K A (bLen n s.1) T).card +
      2 * 2^s.2.1 * 2^(T-levels B n)

lemma step_bank {K : MachineB} (hf : PrefixFree K) {j : ℕ} (hj : CodesB j K)
    {A B : Bits} {n : ℕ} {s : BState} (hg : s.2.1 < levels B n)
    (h : bankB K A B n s) (i k : ℕ) : bankB K A B n (stepB i j A B n k s) := by
  rw [stepB]
  split
  · split
    next hp =>
      intro T ht
      simp only [show bLen n (s.1+1) = bLen n s.1 + 1 by unfold bLen; omega] at ht ⊢
      have ht' : bLen n s.1 + levels B n ≤ T := by omega
      have h₁ := h T ht'
      have h₂ := pay_le hf hj hg ht' hp
      rw [Nat.add_mul]
      rw [mul_assoc 2] at h₁
      rw [mul_assoc 4] at h₂
      rw [mul_assoc 2]
      omega
    · intro T ht
      simp only [Nat.add_mul,pow_succ]
      have h₁ := h T ht
      nlinarith only [h₁]
  · exact h

lemma bank_fit {K : MachineB} {A B : Bits} {n : ℕ} {s : BState}
    (hg : s.2.1 < levels B n) (h : bankB K A B n s) : fitsB (levels B n) s.2.1 s.2.2 := by
  let T := bLen n s.1 + levels B n
  have he := h T le_rfl
  have hb : (spentB K A (bLen n s.1) T).card ≤ 2^T :=
    (card_filter_le _ _).trans (size_words T).le
  have hh : 2^T = 2^levels B n * 2^(T-levels B n) := by
    rw [← pow_add, Nat.add_sub_of_le (show levels B n ≤ T by unfold T; omega)]
  have hu : s.2.2 ≤ 2^levels B n + 2*2^s.2.1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 2^(T-levels B n) by positivity)
    rw [Nat.add_mul,← hh]
    exact he.trans (Nat.add_le_add_right hb _)
  have hg' : 2^(s.2.1+1) ≤ 2^levels B n := Nat.pow_le_pow_right (by decide) hg
  rw [pow_succ] at hg'
  refine ⟨hg,?_⟩
  rw [pow_add _ _ 2]
  omega

def liveB (P : MachineB) (B : Bits) (n t g : ℕ) :=
  ∃ z : Bits, z.length = t ∧ 2 * ((wordsB (bLen n t)).filter
    (lowB P B (bLen n t) (pickB (rLen B n) g ++ z))).card < 2^bLen n t

lemma live_ex (P : MachineB) (B : Bits) (n t : ℕ) :
    ∃ g, g < levels B n ∧ liveB P B n t g := by
  obtain ⟨y,hy,hh⟩ := plain_rich P B (bLen n t)
  rw [brLen] at hy
  obtain ⟨g,hg,he⟩ := pick_ex (p := y.take (rLen B n)) (n := rLen B n)
    (by rw [List.length_take,hy]; omega)
  exact ⟨g,hg,y.drop (rLen B n), by rw [List.length_drop,hy]; omega,
    by rw [he,List.take_append_drop]; exact hh⟩

lemma ready_pay {i j n k t g : ℕ} {A B : Bits} {P : MachineB} (hi : CodesB i P)
    (hr : readyB i j A B n k t g) (hl : liveB P B n t g) : paysB j A B n k t g := by
  obtain ⟨z,hz,hlt⟩ := hl
  obtain ⟨a,ha,rfl⟩ := pick_ex hz
  let Y := pickB (rLen B n) g ++ pickB t a
  let X := (wordsB (bLen n t)).filter (lowB P B (bLen n t) Y)
  let Z := (wordsB (bLen n t)).filter fun x =>
    hitB j k (xmB A (bLen n t) x) (limB B n t g)
  have hc : wordsB (bLen n t) ⊆ X ∪ Z := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := pick_ex (mem_words.mp hx)
    rw [mem_union]
    rcases hr a ha m hm with ⟨s,hs,hh⟩|h
    · exact Or.inl (mem_filter.mpr ⟨hx,s,hs,hit_ok hi hh⟩)
    · exact Or.inr (mem_filter.mpr ⟨hx,h⟩)
  have he := (card_le_card hc).trans (card_union_le X Z)
  rw [size_words] at he
  change 2*X.card < 2^bLen n t at hlt
  change 2^bLen n t ≤ 2*Z.card
  omega

lemma walk_good {P K : MachineB} {i j : ℕ} (hi : CodesB i P) (hj : CodesB j K)
    (hf : PrefixFree K) (A B : Bits) (n k : ℕ) :
    let s := walkB i j A B n k
    (∃ g, s.2.1 ≤ g ∧ g < levels B n ∧ liveB P B n s.1 g) ∧ bankB K A B n s := by
  induction k with
  | zero =>
    obtain ⟨g,hg⟩ := live_ex P B n 0
    exact ⟨⟨g,Nat.zero_le _,hg⟩,fun _ _ => by simp [walkB]⟩
  | succ k ih =>
    rw [walkB]
    obtain ⟨⟨g,hl,hg,he⟩,hb⟩ := ih
    refine ⟨?_,step_bank hf hj (hl.trans_lt hg) hb i k⟩
    rw [stepB]
    split
    next hr =>
      split
      · obtain ⟨m,hm⟩ := live_ex P B n ((walkB i j A B n k).1 + 1)
        exact ⟨m,Nat.zero_le _,hm⟩
      next hp =>
        have hn : (walkB i j A B n k).2.1 ≠ g := by
          intro e
          apply hp
          exact ready_pay hi hr (e.symm ▸ he)
        exact ⟨g, Nat.lt_of_le_of_ne hl hn,hg,he⟩
    · exact ⟨g,hl,hg,he⟩

-- The bounded cursor attains a maximum. From then on the state is frozen.
lemma walk_end {P K : MachineB} {i j : ℕ} (hi : CodesB i P) (hj : CodesB j K)
    (hf : PrefixFree K) (A B : Bits) (n : ℕ) :
    ∃ k, let s := walkB i j A B n k
         fitsB (levels B n) s.2.1 s.2.2 ∧
          ∀ l ≥ k, ¬ readyB i j A B n l s.1 s.2.1 := by
  let f := walkB i j A B n
  let U := Set.range (fun k => (f k).2.2)
  have fit (k : ℕ) : fitsB (levels B n) (f k).2.1 (f k).2.2 := by
    obtain ⟨⟨_,hl,hg,-⟩,hb⟩ := walk_good hi hj hf A B n k
    exact bank_fit (hl.trans_lt hg) hb
  have hb : BddAbove U := by
    refine ⟨2^(levels B n + 2),?_⟩
    rintro _ ⟨k,rfl⟩
    exact (Nat.le_add_right _ _).trans (fit k).2
  obtain ⟨k,hk⟩ := Nat.sSup_mem (s := U) ⟨_,0,rfl⟩ hb
  have hmax (l : ℕ) : (f l).2.2 ≤ (f k).2.2 :=
    (le_csSup hb (show (f l).2.2 ∈ U from ⟨l,rfl⟩)).trans_eq hk.symm
  refine ⟨k,fit k,?_⟩
  intro l hkl hr
  have he : f k = f l := by
    rcases walk_mono i j A B n hkl with h|h
    · exact h
    · change (f k).2.2 + 2*2^(f k).2.1 ≤ (f l).2.2 at h
      have := hmax l
      have : 0 < 2^(f k).2.1 := by positivity
      omega
  change readyB i j A B n l (f k).1 (f k).2.1 at hr
  have h₁ := hmax (l+1)
  rw [he] at hr h₁
  change (stepB i j A B n l (f l)).2.2 ≤ (f l).2.2 at h₁
  rw [stepB,if_pos hr] at h₁
  have : 0 < 2^(f l).2.1 := by positivity
  split at h₁ <;> simp only at h₁ <;> omega

open Filter

lemma find_pair {P K : MachineB} {i j : ℕ} (hi : CodesB i P) (hj : CodesB j K)
    {A B : Bits} {n k t g : ℕ} (h : ∀ l ≥ k, ¬ readyB i j A B n l t g) :
    ∃ z x : Bits, z.length = t ∧ x.length = bLen n t ∧
      ¬ lowB P B (bLen n t) (pickB (rLen B n) g ++ z) x ∧
        ¬ cheapB K (limB B n t g) (xmB A (bLen n t) x) := by
  by_contra! hno
  have ev : ∀ᶠ l in atTop, readyB i j A B n l t g := by
    simp only [readyB, ← mem_range, eventually_all_finset]
    intro a ha m hm
    have hz := pick_len (mem_range.mp ha)
    have hx := pick_len (mem_range.mp hm)
    by_cases he : lowB P B (bLen n t) (pickB (rLen B n) g ++ pickB t a)
        (pickB (bLen n t) m)
    · obtain ⟨s,hs,hp⟩ := he
      filter_upwards [hit_later hi hp] with l hq
      exact Or.inl ⟨s,hs,hq⟩
    · filter_upwards [hit_later hj (hno _ _ hz hx he)] with l hl
      exact Or.inr hl
  obtain ⟨l,hle,hv⟩ := (Eventually.and (eventually_ge_atTop k) ev).exists
  exact h l hle hv

def GoodB (P K : MachineB) (A B : Bits) (d b : ℕ) (x y : Bits) : Prop :=
  0 < b ∧ x.length = b ∧ y.length = csize B.length b ∧ ¬ lowB P B b y x ∧
    ∃ q, yeB B b y [] ∈ K q ∧ ∀ r, xmB A b x ∈ K r → q.length + d < r.length

-- Choose n large enough to absorb both the simulation overhead and the
-- requested gap. At the final state there is a pair with neither loss.
lemma good_ex {P K : MachineB} (hp : Partrec P) (hk : Partrec K) (hf : PrefixFree K)
    (ho : ∀ M : MachineB, Partrec M → PrefixFree M → BetterB K M)
    (A B : Bits) (d : ℕ) : ∃ b x y, GoodB P K A B d b x y := by
  obtain ⟨i,hi,-⟩ := sim_code hp
  obtain ⟨j,hj,-⟩ := sim_code hk
  obtain ⟨V,hV,hpf,hm⟩ := exists_game i j A B
  obtain ⟨a,ha⟩ := ho V hV hpf
  let n := a+d
  obtain ⟨k,hfit,hstop⟩ := walk_end hi hj hf A B n
  let s := walkB i j A B n k
  change fitsB (levels B n) s.2.1 s.2.2 at hfit
  change ∀ l ≥ k, ¬ readyB i j A B n l s.1 s.2.1 at hstop
  obtain ⟨z,x,hz,hx,hp',hk'⟩ := find_pair hi hj hstop
  obtain ⟨q,hq,hl⟩ := ha _ _ (hm n k z hfit hz)
  refine ⟨bLen n s.1,x,pickB (rLen B n) s.2.1 ++ z,
    by unfold bLen; omega,hx,?_,hp',q,hq,?_⟩
  · rw [List.length_append,pick_len hfit.1,hz,brLen]
  · intro r hr
    have hr' : limB B n s.1 s.2.1 ≤ r.length := le_of_not_gt (fun h => hk' ⟨r,hr,h⟩)
    change q.length ≤ (inB B n s z).length + a at hl
    rw [inB,List.length_append,hlen,List.length_append,slot_len hfit,hz] at hl
    unfold limB bLen at hr'
    have := hfit.1
    have hn : n = a+d := rfl
    omega

end

-- Read complete blocks of Y and reconstruct their X blocks. Preserve the
-- unread suffix so that a prefix ending inside a block is handled uniformly.
section Parse
variable {α : Type} [Primcodable α]

def leadB (r : Bits) := r.foldr (fun b n => bif b then n+1 else 0) 0

lemma pr_lead : Primrec leadB :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)).to₂

lemma lead_hdr (n : ℕ) (r : Bits) : leadB (hdr n ++ r) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change leadB (hdr n ++ r) + 1 = n+1
    rw [ih]

lemma lead_run (n : ℕ) : leadB (runB true n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change leadB (runB true n) + 1 = n+1
    rw [ih]

lemma pr_gap {p b : α → ℕ} (hp : Primrec p) (hb : Primrec b) :
    Primrec fun a => gapB (p a) (b a) :=
  Primrec.nat_add.comp (Primrec.succ.comp hb)
    (Primrec.nat_add.comp (Primrec.const 8)
      (Primrec.nat_add.comp hb (Primrec.nat_mul.comp (Primrec.const 2) hp)))

lemma pr_mid {a x : α → Bits} {b : α → ℕ} (ha : Primrec a) (hb : Primrec b) (hx : Primrec x) :
    Primrec (fun u => xmB (a u) (b u) (x u)) :=
  Primrec.list_append.comp (Primrec.list_append.comp ha
    ((pr_runB false).comp (pr_gap (Primrec.list_length.comp ha) hb))) hx

def parseStep (s : Bits × Bits) : Bits × Bits :=
  let b := leadB s.2
  let m := gapB s.1.length b + b
  if m+b ≤ s.2.length then
    (xeB s.1 b ((s.2.drop m).take b),s.2.drop (m+b))
  else s

lemma pr_parseStep : Primrec parseStep := by
  have hb : Primrec fun a : Bits × Bits => leadB a.2 := pr_lead.comp Primrec.snd
  have hm := Primrec.nat_add.comp (pr_gap (Primrec.list_length.comp Primrec.fst) hb) hb
  have hu := Primrec.nat_add.comp hm hb
  have hx := Primrec.list_take.comp hb (Primrec.list_drop.comp hm Primrec.snd)
  exact Primrec.ite (Primrec.nat_le.comp hu (Primrec.list_length.comp Primrec.snd))
    ((Primrec.list_append.comp (pr_mid Primrec.fst hb hx) ((pr_runB false).comp hb)).pair
      (Primrec.list_drop.comp hu Primrec.snd)) Primrec.id

def parseN (w : Bits) : ℕ → Bits × Bits
  | 0 => ([],w)
  | k+1 => parseStep (parseN w k)

def parseB (w : Bits) := parseN w w.length

lemma pr_parse : Primrec parseB := by
  have h : Primrec₂ parseN := by
    refine (Primrec.nat_rec ((Primrec.const ([] : Bits)).pair Primrec.id)
      (pr_parseStep.comp (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
    intro w k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [parseN]
      rw [ih]
  exact h.comp Primrec.id Primrec.list_length

def SyncB (A B : Bits) : Prop :=
  A.length = B.length ∧ ∃ k ≤ B.length, ∀ z, parseN (B ++ z) k = (A,z)

lemma parse_still {A B z : Bits} (h : SyncB A B)
    (hz : z.length < gapB A.length (leadB z) + leadB z + leadB z) :
    parseB (B ++ z) = (A,z) := by
  obtain ⟨-,k,hk,he⟩ := h
  have hle : k ≤ (B ++ z).length := by rw [List.length_append]; omega
  unfold parseB
  generalize (B ++ z).length = n at hle ⊢
  induction n, hle using Nat.le_induction with
  | base => exact he _
  | succ n _ ih =>
    rw [parseN,ih]
    simp only [parseStep,if_neg (not_le.mpr hz)]

lemma sync_next {A B x y : Bits} {b : ℕ} (h : SyncB A B) (hx : x.length = b)
    (hy : y.length = csize B.length b) : SyncB (xeB A b x) (yeB B b y x) := by
  obtain ⟨he,k,hk,hp⟩ := h
  constructor
  · simp only [xeB,xmB,yeB,yfB,List.length_append,hlen,run_len,he,hy,hx,gapB]
    omega
  refine ⟨k+1,by simp only [yeB,yfB,List.length_append,hlen,run_len]; omega,?_⟩
  intro z
  let r := hdr b ++ y ++ runB false b
  have hr : r.length = gapB A.length b+b := by
    simp only [r,List.length_append,hlen,run_len,he,hy,gapB]
  have hw : yeB B b y x ++ z = B ++ (r ++ x ++ z) := by
    simp only [r,yeB,yfB,List.append_assoc]
  rw [hw,parseN,hp]
  have hl : leadB (r ++ x ++ z) = b := by simp [r,List.append_assoc,lead_hdr]
  have hd : gapB A.length b + b + b ≤ (r ++ x ++ z).length := by
    rw [List.length_append,List.length_append,hr,hx]; omega
  simp only [parseStep,hl,if_pos hd]
  have h1 : ((r ++ x ++ z).drop (gapB A.length b+b)).take b = x := by
    rw [← hr,List.append_assoc,List.drop_left,← hx,List.take_left]
  have h2 : (r ++ x ++ z).drop (gapB A.length b+b+b) = z := by
    rw [show gapB A.length b+b+b = (r ++ x).length by rw [List.length_append,hr,hx],
      List.drop_left]
  rw [h1,h2]

def earlyX (w : Bits) := (parseB w).1 ++ runB false (parseB w).2.length

def padY (w : Bits) :=
  let b := leadB (parseB w).2
  w ++ runB false (gapB (parseB w).1.length b + b - (parseB w).2.length)

lemma pr_earlyX : Primrec earlyX :=
  Primrec.list_append.comp (Primrec.fst.comp pr_parse)
    ((pr_runB false).comp (Primrec.list_length.comp (Primrec.snd.comp pr_parse)))

lemma pr_padY : Primrec padY := by
  have hb := pr_lead.comp (Primrec.snd.comp pr_parse)
  exact Primrec.list_append.comp Primrec.id ((pr_runB false).comp
    (Primrec.nat_sub.comp (Primrec.nat_add.comp
      (pr_gap (Primrec.list_length.comp (Primrec.fst.comp pr_parse)) hb) hb)
        (Primrec.list_length.comp (Primrec.snd.comp pr_parse))))

lemma before_eq {A B y : Bits} {b l : ℕ} (h : SyncB A B) (hb : 0 < b)
    (hy : y.length = csize B.length b) (hl : l ≤ gapB B.length b) :
    earlyX (B ++ (hdr b ++ y).take l) = A ++ runB false l := by
  have hw : ((hdr b ++ y).take l).length = l := by
    rw [List.length_take,List.length_append,hlen,hy]
    exact min_eq_left hl
  have hh : parseB (B ++ (hdr b ++ y).take l) = (A,(hdr b ++ y).take l) := by
    apply parse_still h
    rw [hw,h.1]
    by_cases hle : l ≤ b
    · have he : (hdr b ++ y).take l = runB true l := by
        rw [hdr,List.append_assoc,List.take_append_of_le_length (by rwa [run_len])]
        simp [runB, List.take_replicate, min_eq_left hle]
      rw [he,lead_run]
      unfold gapB
      omega
    · rw [List.take_append,List.take_of_length_le (by rw [hlen]; omega),lead_hdr]
      omega
  simp only [earlyX,hh,hw]

lemma pad_eq {A B y : Bits} {b i : ℕ} (h : SyncB A B) (hb : 0 < b)
    (hy : y.length = csize B.length b) (hi : i ≤ b) :
    padY (yfB B b y ++ runB false i) = yeB B b y [] := by
  let z := hdr b ++ y ++ runB false i
  have hz : z.length = gapB A.length b+i := by
    simp only [z,List.length_append,hlen,run_len,h.1,hy,gapB]
  have hl : leadB z = b := by simp [z,List.append_assoc,lead_hdr]
  have hh := parse_still (z := z) h (by rw [hl,hz]; omega)
  rw [show B ++ z = yfB B b y ++ runB false i by simp only [yfB,z,List.append_assoc]] at hh
  simp only [padY,hh,hl,hz,yeB,List.append_nil,List.append_assoc]
  rw [show gapB A.length b+b-(gapB A.length b+i) = b-i by omega]
  simp only [runB,← List.replicate_add,Nat.add_sub_of_le hi]

end Parse

def plainBest (P : MachineB) := ∀ M : MachineB, Partrec M → BetterB P M

lemma after_map {P : MachineB} (hp : Partrec P) (ho : plainBest P)
    {f : Bits → Bits} (hf : Primrec f) :
    ∃ c : ℕ, ∀ p x, x ∈ P p → ∃ q, f x ∈ P q ∧ q.length ≤ p.length + c := by
  have hM : Partrec fun p => (P p).map f :=
    hp.map (hf.to_comp.comp Computable.snd).to₂
  obtain ⟨c,hc⟩ := ho _ hM
  exact ⟨c,fun p x hx => hc p (f x) ((Part.mem_map_iff _).mpr ⟨_,hx,rfl⟩)⟩

def packetB (A : Bits) (t : ℕ) (z : Bits) :=
  hdr A.length ++ (A ++ (hdr t ++ z))

def oddB (s : ℕ) := decide (s % 2 = 1)

lemma pack_inj {A C z w : Bits} {t l : ℕ} (h : packetB A t z = packetB C l w) :
    A = C ∧ t = l ∧ z = w := by
  obtain ⟨e,h₁⟩ := heq h
  obtain ⟨e',h₂⟩ := fix_split h₁ e
  exact ⟨e',heq h₂⟩

lemma pr_packet {α : Type} [Primcodable α] {a z : α → Bits} {t : α → ℕ}
    (ha : Primrec a) (ht : Primrec t) (hz : Primrec z) :
    Primrec fun u => packetB (a u) (t u) (z u) :=
  Primrec.list_append.comp (pr_hdr.comp (Primrec.list_length.comp ha))
    (Primrec.list_append.comp ha (Primrec.list_append.comp (pr_hdr.comp ht) hz))

-- Store the history and a unary count of the missing suffix. Thus the
-- program length is b + 2p + 2 before the fixed simulation overhead.
lemma describe_mid {P : MachineB} (ho : plainBest P) :
    ∃ d : ℕ, ∀ (A z : Bits) (b : ℕ), z.length ≤ b →
      ∃ q, xmB A b z ∈ P q ∧ q.length ≤ b + 2*A.length + d := by
  let R (p x : Bits) (c : Bits × ℕ × Bits) : Prop :=
    p = packetB c.1 c.2.1 c.2.2 ∧ x = xmB c.1 (c.2.2.length+c.2.1) c.2.2
  have hR : PrimrecPred fun a : Bits × Bits × Bits × ℕ × Bits => R a.1 a.2.1 a.2.2 := by
    have hc : Primrec fun a : Bits × Bits × Bits × ℕ × Bits => a.2.2 := Primrec.snd.comp Primrec.snd
    have hA := Primrec.fst.comp hc
    have ht := Primrec.fst.comp (Primrec.snd.comp hc)
    have hz := Primrec.snd.comp (Primrec.snd.comp hc)
    exact (Primrec.eq.comp Primrec.fst (pr_packet hA ht hz)).and
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
        (pr_mid hA (Primrec.nat_add.comp (Primrec.list_length.comp hz) ht) hz))
  have hu : ∀ a b c d e, R a b c → R a d e → b = d := by
    rintro _ _ ⟨A,t,z⟩ _ ⟨C,l,w⟩ ⟨rfl,rfl⟩ ⟨h,rfl⟩
    change packetB A t z = packetB C l w at h
    obtain ⟨rfl,rfl,rfl⟩ := pack_inj h
    rfl
  obtain ⟨M,hm,he⟩ := make_graph R hR hu
  obtain ⟨d,hd⟩ := ho _ hm
  refine ⟨d+2,?_⟩
  intro A z b hz
  obtain ⟨q,hq,hl⟩ := hd (packetB A (b-z.length) z) (xmB A b z)
    ((he _ _).mpr ⟨(A,b-z.length,z), rfl, by simp [Nat.add_sub_of_le hz]⟩)
  refine ⟨q,hq,?_⟩
  simp only [packetB,List.length_append,hlen] at hl
  omega

-- Store half the copy length in unary, its parity, and the whole string x.
lemma describe_late {P : MachineB} (ho : plainBest P) :
    ∃ d : ℕ, ∀ (A x : Bits) (s : ℕ),
      ∃ q, xmB A x.length x ++ runB false s ∈ P q ∧
        q.length ≤ x.length + 2*A.length + s/2 + d := by
  let R (p v : Bits) (c : Bits × ℕ × Bits) : Prop :=
    p = packetB c.1 (c.2.1/2) (oddB c.2.1 :: c.2.2) ∧
      v = xmB c.1 c.2.2.length c.2.2 ++ runB false c.2.1
  have hR : PrimrecPred fun a : Bits × Bits × Bits × ℕ × Bits => R a.1 a.2.1 a.2.2 := by
    have hc : Primrec fun a : Bits × Bits × Bits × ℕ × Bits => a.2.2 := Primrec.snd.comp Primrec.snd
    have hA := Primrec.fst.comp hc
    have hs := Primrec.fst.comp (Primrec.snd.comp hc)
    have hx := Primrec.snd.comp (Primrec.snd.comp hc)
    have he := (Primrec.eq.comp (Primrec.nat_mod.comp hs (Primrec.const 2)) (Primrec.const 1)).decide
    exact (Primrec.eq.comp Primrec.fst (pr_packet hA (Primrec.nat_div.comp hs (Primrec.const 2))
      (Primrec.list_cons.comp he hx))).and
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.list_append.comp
        (pr_mid hA (Primrec.list_length.comp hx) hx) ((pr_runB false).comp hs)))
  have hu : ∀ a b c d e, R a b c → R a d e → b = d := by
    rintro _ _ ⟨A,t,z⟩ _ ⟨C,l,w⟩ ⟨rfl,rfl⟩ ⟨h,rfl⟩
    change packetB A (t/2) (oddB t :: z) = packetB C (l/2) (oddB l :: w) at h
    obtain ⟨rfl,hq,he⟩ := pack_inj h
    obtain ⟨hp,rfl⟩ := List.cons.inj he
    have he' : t = l := by
      simp only [oddB,decide_eq_decide] at hp
      omega
    subst l
    rfl
  obtain ⟨M,hm,he⟩ := make_graph R hR hu
  obtain ⟨d,hd⟩ := ho _ hm
  refine ⟨d+3,?_⟩
  intro A x s
  obtain ⟨q,hq,hl⟩ := hd (packetB A (s/2) (oddB s :: x))
    (xmB A x.length x ++ runB false s) ((he _ _).mpr ⟨(A,s,x),rfl,rfl⟩)
  refine ⟨q,hq,?_⟩
  simp only [packetB,List.length_append,hlen,List.length_cons] at hl
  omega

lemma take_chunk (A X Z : Bits) (l : ℕ) (h : l ≤ X.length) :
    (A ++ X ++ Z).take (A.length + l) = A ++ X.take l := by
  rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
    List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]

lemma take_run {n l : ℕ} (h : l ≤ n) : (runB false n).take l = runB false l := by
  simp [runB,List.take_replicate,min_eq_left h]

lemma mid_len {A B x y : Bits} {b : ℕ} (he : A.length = B.length)
    (hx : x.length = b) (hy : y.length = csize B.length b) :
    (xmB A b x).length = (yeB B b y []).length := by
  simp only [xmB, yeB, yfB, List.length_append,run_len,he,hy,hx,hlen,
    List.length_nil,gapB]
  omega

def localBound (P : MachineB) (c : ℕ) (a b : Bits) :=
  ∀ p, b ∈ P p → ∃ q, a ∈ P q ∧ q.length ≤ p.length + c

lemma uniform_bound {P : MachineB} (hp : Partrec P) (ho : plainBest P) :
    ∃ c : ℕ, ∀ (A B x y : Bits) (b : ℕ),
      SyncB A B → 0 < b → x.length = b → y.length = csize B.length b →
      ¬lowB P B b y x →
      ∀ n, A.length ≤ n → n ≤ (xeB A b x).length →
      localBound P c ((xeB A b x).take n) ((yeB B b y x).take n) := by
  obtain ⟨c₁,h₁⟩ := after_map hp ho pr_earlyX
  obtain ⟨c₂,h₂⟩ := after_map hp ho pr_padY
  obtain ⟨c₃,h₃⟩ := describe_mid ho
  obtain ⟨c₄,h₄⟩ := describe_late ho
  refine ⟨c₁+c₂+c₃+c₄,?_⟩
  intro A B x y b h hb hx hy hn n hlo hhi
  have he := h.1
  have hgap : (hdr b ++ y).length = gapB B.length b := by
    rw [List.length_append,hlen,hy]; rfl
  have hA : (A ++ runB false (gapB A.length b)).length = B.length + gapB B.length b := by
    rw [List.length_append,run_len,he]
  have hB : (yfB B b y).length = B.length + gapB B.length b := by
    rw [yfB,List.append_assoc,List.length_append,hgap]
  by_cases hfirst : n ≤ B.length + gapB B.length b
  · let l := n - B.length
    have hl : l ≤ gapB B.length b := by unfold l; omega
    have hn' : n = B.length + l := by unfold l; omega
    have ht : (xeB A b x).take n = A ++ runB false l := by
      unfold xeB xmB
      rw [List.append_assoc (A ++ _) x,hn',← he,
        take_chunk _ _ _ _ (by rw [run_len,he]; exact hl),
        take_run (by rwa [he])]
    have hu : (yeB B b y x).take n = B ++ (hdr b ++ y).take l := by
      unfold yeB yfB
      rw [List.append_assoc B (hdr b),List.append_assoc (B ++ _) _ x,hn',
        take_chunk _ _ _ _ (by rwa [hgap])]
    rw [ht,hu,← before_eq h hb hy hl]
    intro p hpp
    obtain ⟨q,hq,hql⟩ := h₁ p _ hpp
    exact ⟨q,hq,by omega⟩
  by_cases hmid : n ≤ B.length + gapB B.length b + b
  · let i := n - (B.length + gapB B.length b)
    have hi : i ≤ b := by unfold i; omega
    have hn' : n = B.length + gapB B.length b + i := by unfold i; omega
    have ht : (xeB A b x).take n = xmB A b (x.take i) := by
      unfold xeB xmB
      rw [hn',← hA,take_chunk _ _ _ _ (by rwa [hx])]
    have hu : (yeB B b y x).take n = yfB B b y ++ runB false i := by
      unfold yeB
      rw [hn',← hB,take_chunk _ _ _ _ (by rwa [run_len]),take_run hi]
    rw [ht,hu]
    intro p hpp
    obtain ⟨r,hr,hrl⟩ := h₂ p _ hpp
    rw [pad_eq h hb hy hi] at hr
    have hr' : b + 2*B.length ≤ r.length := by
      by_contra! hlt
      exact hn ⟨0,by omega,r,by simpa using hr,by omega⟩
    obtain ⟨q,hq,hql⟩ := h₃ A (x.take i) b (by rw [List.length_take]; omega)
    exact ⟨q,hq,by omega⟩
  · let s := n - (xmB A b x).length
    have hlen : (xmB A b x).length = B.length + gapB B.length b + b := by
      rw [xmB,List.length_append,hA,hx]
    have hs : s ≤ b := by
      rw [xeB,List.length_append,run_len] at hhi
      unfold s; omega
    have hn' : n = (xmB A b x).length + s := by unfold s; omega
    have ht : (xeB A b x).take n = xmB A b x ++ runB false s := by
      rw [xeB,hn',List.take_append,List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left,take_run hs]
    have hu : (yeB B b y x).take n = yeB B b y (x.take s) := by
      rw [hn',mid_len he hx hy]
      simp only [yeB,List.append_nil]
      rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
    rw [ht,hu]
    intro p hpp
    have hr : b + 2*B.length + s/2 ≤ p.length :=
      le_of_not_gt fun hlt => hn ⟨s,by omega,p,hpp,hlt⟩
    obtain ⟨q,hq,hql⟩ := h₄ A x s
    rw [hx] at hq
    exact ⟨q,hq,by omega⟩

def SpikeB (K : MachineB) (d : ℕ) (A B : Bits) : Prop :=
  ∃ n ≤ A.length, ∃ q, B.take n ∈ K q ∧
    ∀ r, A.take n ∈ K r → q.length+d < r.length

lemma spike_of_good {P K : MachineB} {A B x y : Bits} {b d : ℕ}
    (he : A.length = B.length) (h : GoodB P K A B d b x y) :
    SpikeB K d (xeB A b x) (yeB B b y x) := by
  obtain ⟨-,hx,hy,-,q,hq,hs⟩ := h
  refine ⟨(xmB A b x).length,by rw [xeB,List.length_append]; omega,q,?_,?_⟩
  · rw [mid_len he hx hy]
    simp only [yeB,List.append_nil,List.take_left] at hq ⊢
    exact hq
  · rw [xeB,List.take_left]
    exact hs

lemma limitB (F : ℕ → Bits) (hpre : ∀ d, F d <+: F (d+1))
    (hlen : ∀ d, d ≤ (F d).length) :
    ∃ x : SeqB, ∀ d n, n ≤ (F d).length → initSeg x n = (F d).take n := by
  let x : SeqB := fun i => (F (i+1))[i]?.getD false
  have hn {a b : ℕ} (h : a ≤ b) : F a <+: F b := by
    induction b,h using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ b _ ih => exact ih.trans (hpre _)
  refine ⟨x,?_⟩
  intro d n h
  apply List.ext_getElem (by simp [initSeg,min_eq_left h])
  intro i hi hj
  simp only [initSeg,List.getElem_ofFn,List.getElem_take]
  have ha : i < (F (i+1)).length := hlen _
  have hb : i < (F d).length := by rw [List.length_take] at hj; omega
  change (F (i+1))[i]?.getD false = (F d)[i]
  rw [List.getElem?_eq_getElem ha,Option.getD_some]
  rcases le_total (i+1) d with h'|h'
  · exact (hn h').getElem ha
  · exact ((hn h').getElem hb).symm

lemma take_extB {A B : Bits} {n : ℕ} (hab : A <+: B) (hn : n ≤ A.length) :
    B.take n = A.take n := by
  obtain ⟨z,rfl⟩ := hab
  exact List.take_append_of_le_length hn

def nextB (t : ℕ → Bits → Bits → ℕ) (f g : ℕ → Bits → Bits → Bits)
    (d : ℕ) (z : Bits × Bits) : Bits × Bits :=
  (xeB z.1 (t d z.1 z.2) (f d z.1 z.2),
   yeB z.2 (t d z.1 z.2) (g d z.1 z.2) (f d z.1 z.2))

-- Iterate with gaps d = 0, 1, ... . The same constant works at every prefix.
lemma infinite_pair {P K : MachineB} (hp : Partrec P) (ho : plainBest P)
    (hex : ∀ d A B, ∃ b x y, GoodB P K A B d b x y) :
    ∃ x y : SeqB, LeC x y ∧
      ∀ d : ℕ, ∃ n q, initSeg y n ∈ K q ∧
        ∀ r, initSeg x n ∈ K r → q.length+d < r.length := by
  choose t f g hg using hex
  let Z (d : ℕ) := Nat.rec (motive := fun _ => Bits × Bits) ([],[]) (nextB t f g) d
  let A (d : ℕ) := (Z d).1
  let B (d : ℕ) := (Z d).2
  let b (d : ℕ) := t d (A d) (B d)
  let u (d : ℕ) := f d (A d) (B d)
  let v (d : ℕ) := g d (A d) (B d)
  have hA (d : ℕ) : A (d+1) = xeB (A d) (b d) (u d) := rfl
  have hB (d : ℕ) : B (d+1) = yeB (B d) (b d) (v d) (u d) := rfl
  have h (d : ℕ) : GoodB P K (A d) (B d) d (b d) (u d) (v d) := hg _ _ _
  have hs (d : ℕ) : SyncB (A d) (B d) := by
    induction d with
    | zero => exact ⟨rfl,0,le_rfl,fun _ => rfl⟩
    | succ d ih => exact sync_next ih (h d).2.1 (h d).2.2.1
  have hlen (d : ℕ) : d ≤ (A d).length := by
    induction d with
    | zero => exact Nat.zero_le _
    | succ d ih =>
      rw [hA,xeB,xmB]
      simp only [List.length_append,run_len]
      have := (h d).1
      omega
  have ha (d : ℕ) : A d <+: A (d+1) := by
    rw [hA,xeB,xmB]
    exact ((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)
  have hb (d : ℕ) : B d <+: B (d+1) := by
    rw [hB,yeB,yfB]
    simp only [List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨x,hx⟩ := limitB A ha hlen
  obtain ⟨y,hy⟩ := limitB B hb (fun d => (hlen d).trans_eq (hs d).1)
  refine ⟨x,y,?_,?_⟩
  · obtain ⟨c,hc⟩ := uniform_bound hp ho
    have all (d n : ℕ) (hle : n ≤ (A d).length) :
        localBound P c ((A d).take n) ((B d).take n) := by
      induction d with
      | zero =>
        have hn : n = 0 := Nat.eq_zero_of_le_zero hle
        subst n
        exact fun p he => ⟨p,he,Nat.le_add_right _ _⟩
      | succ d ih =>
        by_cases hprev : n ≤ (A d).length
        · rw [take_extB (ha d) hprev,take_extB (hb d) (hprev.trans_eq (hs d).1)]
          exact ih hprev
        · obtain ⟨hpos,hl,hr,hlow,-⟩ := h d
          exact hc _ _ _ _ _ (hs d) hpos hl hr hlow n (le_of_not_ge hprev) hle
    intro V hv
    obtain ⟨a,hv'⟩ := ho V hv
    refine ⟨P,a+c,hp,?_⟩
    intro n p hpp
    obtain ⟨r,hr,hpl⟩ := hv' p _ hpp
    rw [hy n n ((hlen n).trans_eq (hs n).1)] at hr
    obtain ⟨q,hq,hql⟩ := all n n (hlen n) r hr
    rw [hx n n (hlen n)]
    exact ⟨q,hq,by omega⟩
  · intro d
    have he : SpikeB K d (A (d+1)) (B (d+1)) := spike_of_good (hs d).1 (h d)
    obtain ⟨n,hn,q,hq,hg'⟩ := he
    refine ⟨n,q,?_,?_⟩
    · rw [hy (d+1) n (hn.trans_eq (hs (d+1)).1)]
      exact hq
    · rw [hx (d+1) n hn]
      exact hg'

theorem counter_pair : ∃ x y : SeqB, LeC x y ∧ ¬ LeK x y := by
  obtain ⟨P,hp,-,hop⟩ := universalB false
  obtain ⟨K,hk,hf,hok⟩ := universalB true
  have po : plainBest P := fun M hm => hop M hm (by simp)
  have ko : ∀ M : MachineB, Partrec M → PrefixFree M → BetterB K M :=
    fun M hm hh => hok M hm (fun _ => hh)
  obtain ⟨x,y,hC,hs⟩ := infinite_pair hp po
    (fun d A B => good_ex hp hk (hf rfl) ko A B d)
  refine ⟨x,y,hC,?_⟩
  intro hK
  obtain ⟨M,c,hm,hpf,hd⟩ := hK K hk (hf rfl)
  obtain ⟨a,ha⟩ := ko M hm hpf
  obtain ⟨n,q,hq,hgap⟩ := hs (c+a)
  obtain ⟨p,hp',hl⟩ := hd n q hq
  obtain ⟨r,hr,hrl⟩ := ha p _ hp'
  have := hgap r hr
  omega

end PlainPrefixSeparation

theorem OMA.disproof : ¬ (type_of% @OMA.S_c_reducible_implies_k_reducible.main) := by
  intro h
  obtain ⟨x, y, hc, hk⟩ := PlainPrefixSeparation.counter_pair
  exact hk (h x y hc)

import OMAStatements.S_mo_481051

/- Direct construction by finite conditions and iterated limits.

Write A for the first arithmetic jump of the empty set. Build a sequence
of finite diagrams arithmetically in A. The bottom layer X never changes
a committed bit. Higher layers can change their guesses, with agreement
along nested trees of true stages. The first bit of layer i codes bit i
of the arithmetic jump of A. Each layer can be recovered by taking column
limits in the preceding layer, so the arithmetic jump of X reads all the bits.

To keep A from being arithmetic in X, diagonalize against arithmetic tests
of finite diagrams of bounded height. Commitments constrain only the next
layer down. Consequently, a finite obstruction to a test needs at most one
extra layer, which gives the induction step for negated formulas. -/

open OMA.S_mo_481051 Encodable Denumerable Nat.Partrec
open scoped Classical
noncomputable section
namespace Direct481051

section Logic
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/- Arithmetic formulas with primitive recursive term substitution. All
quantified sorts are coded by natural numbers. -/
inductive Ar (X : Set ℕ) : {α : Type} → [Primcodable α] → (α → Prop) → Prop
  | base {α : Type} [Primcodable α] {p : α → Prop} : PrimrecPred p → Ar X p
  | ask : Ar X (fun n => n ∈ X)
  | sub {α β : Type} [Primcodable α] [Primcodable β] {p : β → Prop} {f : α → β} :
      Ar X p → Primrec f → Ar X (fun a => p (f a))
  | neg {α : Type} [Primcodable α] {p : α → Prop} : Ar X p → Ar X (fun a => ¬ p a)
  | both {α : Type} [Primcodable α] {p q : α → Prop} :
      Ar X p → Ar X q → Ar X (fun a => p a ∧ q a)
  | proj {α β : Type} [Primcodable α] [Primcodable β] {p : α × β → Prop} :
      Ar X p → Ar X (fun a => ∃ b, p (a,b))

variable {p q : α → Prop}

theorem Ar.congr (h : Ar X p) (e : ∀ a, p a ↔ q a) : Ar X q :=
  (show p = q from funext fun a => propext (e a)) ▸ h

theorem Ar.ex {r : α → β → Prop} (h : Ar X (fun z : α × β => r z.1 z.2)) :
    Ar X (fun x => ∃ y, r x y) := h.proj

theorem Ar.all {r : α → β → Prop} (h : Ar X (fun z : α × β => r z.1 z.2)) :
    Ar X (fun x => ∀ y, r x y) := h.neg.proj.neg.congr fun _ => by simp

theorem Ar.imp (hp : Ar X p) (hq : Ar X q) : Ar X (fun x => p x → q x) :=
  (hp.both hq.neg).neg.congr fun _ => by simp

theorem Ar.iff (hp : Ar X p) (hq : Ar X q) : Ar X (fun x => p x ↔ q x) :=
  ((hp.imp hq).both (hq.imp hp)).congr fun _ => iff_iff_implies_and_implies.symm

theorem Ar.disj (hp : Ar X p) (hq : Ar X q) : Ar X (fun x => p x ∨ q x) :=
  (hp.neg.both hq.neg).neg.congr fun _ => by tauto

theorem arEq {f g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Ar X (fun a => f a = g a) := .base (Primrec.eq.comp hf hg)

theorem arLt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Ar X (fun a => f a < g a) := .base (Primrec.nat_lt.comp hf hg)

theorem arLe {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Ar X (fun a => f a ≤ g a) := .base (Primrec.nat_le.comp hf hg)

theorem arMem {f : α → β} {g : α → List β} (hf : Primrec f) (hg : Primrec g) :
    Ar X (fun a => f a ∈ g a) := by
  exact (Ar.base ((Primrec.eq (α := β)).exists_mem_list.comp hg hf)).congr
    fun a => by simp

theorem arEmits : Ar X (fun a : ℕ × Cert => Emits a.1 a.2) := by
  have h := Primrec.unpair.comp (Primrec.fst (α := ℕ) (β := Cert))
  have hf := Primrec.fst.comp h
  have hs := Primrec.snd.comp h
  have hw := (Primrec.snd (α := ℕ) (β := Cert))
  have hb := Primrec.snd.comp hw
  have hq := Primrec.snd.comp hb
  have hc := (Primrec.ofNat Code).comp (Primrec.nat_sub.comp hf (Primrec.const 1))
  have he := Code.primrec_evaln.comp (((Primrec.fst.comp hw).pair hc).pair
    (Primrec₂.natPair.comp hs (Primrec.fst.comp hb)))
  have hz := arEq (X := X) hf (Primrec.const 0)
  exact (hz.both (arEq hq (Primrec.list_cons.comp (hs.pair (Primrec.const true))
    (Primrec.const [])))).disj
    (hz.neg.both (arEq he (Primrec.option_some.comp (Primrec.encode.comp hq))))

theorem arJump (h : Ar X (fun n => n ∈ Y)) : Ar X (fun e => e ∈ jump Y) := by
  unfold jump
  change Ar X (fun e => ∃ w : Cert, Emits e w ∧ ∀ q ∈ w.2.2, (q.1 ∈ Y ↔ q.2 = true))
  apply Ar.ex
  apply Ar.both arEmits
  apply Ar.all
  exact (arMem Primrec.snd (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp Primrec.fst)))).imp
    ((h.sub (Primrec.fst.comp Primrec.snd)).iff
      (arEq (Primrec.snd.comp Primrec.snd) (Primrec.const true)))

theorem arIter (k : ℕ) : Ar X (fun n => n ∈ jump^[k] X) := by
  induction k with
  | zero => exact .ask
  | succ k ih => rw [Function.iterate_succ_apply']; exact arJump ih

def tag (n : ℕ) := Nat.pair 0 n

theorem tagPR : Primrec tag := Primrec₂.natPair.comp (Primrec.const 0) Primrec.id

theorem tag_iff (n : ℕ) : tag n ∈ jump X ↔ n ∈ X := by
  constructor
  · rintro ⟨w,he,h⟩
    simp [Emits,tag] at he
    exact (h (n,true) (by rw [he]; simp)).2 rfl
  · intro hn
    exact ⟨(0,0,[(n,true)]),by simp [Emits,tag],by simpa using hn⟩


abbrev Questions := List (ℕ × Bool)

def Answers (X : Set ℕ) (l : Questions) : Prop :=
  ∀ q ∈ l, (q.1 ∈ X ↔ q.2 = true)

def clash : Questions := [(0,true),(0,false)]

theorem noClash : ¬ Answers X clash := by
  intro h
  have a := (h (0,true) (by simp [clash])).2 rfl
  exact Bool.false_ne_true ((h (0,false) (by simp [clash])).1 a)

theorem program {f : α → ℕ} (hf : Primrec f) :
    ∃ c : Code, ∀ a y, (∃ t, Code.evaln t c (encode a) = some y) ↔ y = f a := by
  have h := Primrec.option_getD.comp ((Primrec.option_map₁ hf).comp Primrec.decode)
    (Primrec.const 0)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec (Primrec.nat_iff.mp h))
  refine ⟨c,fun a y => ?_⟩
  change (∃ t, y ∈ Code.evaln t c (encode a)) ↔ _
  rw [← Code.evaln_complete,hc]
  change y ∈ Part.some (((decode (encode a)).map f).getD 0) ↔ _
  simp

/-- Compile one existential block with a finite oracle test into a jump query. -/
theorem compileBlock {F : α × β → Questions} (hf : Primrec F) :
    ∃ g : α → ℕ, Primrec g ∧
      ∀ a, (∃ b, Answers X (F (a,b))) ↔ g a ∈ jump X := by
  let G : ℕ → Questions := fun n => ((decode (α := α × β) n).map F).getD clash
  have hg : Primrec G := Primrec.option_getD.comp
    ((Primrec.option_map₁ hf).comp Primrec.decode) (Primrec.const _)
  obtain ⟨c,hc⟩ := program (Primrec.encode.comp hg)
  simp only [encode_nat] at hc
  refine ⟨fun a => Nat.pair (encode c + 1) (encode a),
    Primrec₂.natPair.comp (Primrec.const _) Primrec.encode, fun a => ?_⟩
  constructor
  · rintro ⟨b,hb⟩
    obtain ⟨t,ht⟩ := (hc (Nat.pair (encode a) (encode b)) (encode (F (a,b)))).2
      (by simp only [G,← encode_prod_val,encodek]; rfl)
    refine ⟨(t,encode b,F (a,b)), Or.inr ⟨?_,?_⟩,hb⟩
    · simp
    · simpa using ht
  · rintro ⟨⟨t,v,l⟩,he,hl⟩
    simp [Emits] at he
    have hx := encode_injective ((hc (Nat.pair (encode a) v) (encode l)).1 ⟨t,he⟩)
    change Answers X l at hl
    rw [hx] at hl
    unfold G at hl
    rw [decode_prod_val,Nat.unpair_pair] at hl
    simp only [encodek,Option.bind_some] at hl
    cases h : decode (α := β) v with
    | none =>
      rw [h] at hl
      exact (noClash hl).elim
    | some b =>
      rw [h] at hl
      exact ⟨b,hl⟩

theorem compileTest {F : α → Questions} (hf : Primrec F) :
    ∃ g : α → ℕ, Primrec g ∧ ∀ a, Answers X (F a) ↔ g a ∈ jump X := by
  obtain ⟨g,hg,he⟩ := compileBlock (β := ℕ) (X := X) (hf.comp Primrec.fst)
  exact ⟨g,hg,fun a => by simpa using he a⟩

def AtLevel (X : Set ℕ) (k : ℕ) (p : α → Prop) : Prop :=
  ∃ f : α → ℕ, Primrec f ∧ ∀ a, p a ↔ f a ∈ jump^[k] X

theorem AtLevel.higher {j k : ℕ} (h : AtLevel X j p) (le : j ≤ k) :
    AtLevel X k p := by
  induction k,le using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    obtain ⟨f,hf,he⟩ := ih
    exact ⟨_,tagPR.comp hf,fun a => by rw [Function.iterate_succ_apply',tag_iff,he]⟩

theorem singlePR {f : α → ℕ} (hf : Primrec f) (b : Bool) :
    Primrec fun a => [(f a,b)] :=
  Primrec.list_cons.comp (hf.pair (Primrec.const b)) (Primrec.const [])

theorem Ar.level (h : Ar X p) : ∃ k, AtLevel X k p := by
  induction h with
  | @base α _ p hp =>
    obtain ⟨f,hf,he⟩ := compileTest (X := X)
      (Primrec.ite hp (Primrec.const ([] : Questions)) (Primrec.const clash))
    refine ⟨1,f,hf,fun a => ?_⟩
    change p a ↔ f a ∈ jump X
    rw [← he]
    by_cases ha : p a
    · simp [ha,Answers]
    · simp [ha,noClash]
  | ask => exact ⟨0,id,Primrec.id,fun _ => .rfl⟩
  | sub _ hf ih =>
    obtain ⟨k,g,hg,he⟩ := ih
    exact ⟨k,_,hg.comp hf,fun a => he _⟩
  | neg _ ih =>
    obtain ⟨k,g,hg,he⟩ := ih
    obtain ⟨f,hf,hh⟩ := compileTest (X := jump^[k] X) (singlePR hg false)
    exact ⟨k+1,f,hf, fun a => by rw [Function.iterate_succ_apply',← hh]; simp [Answers,he]⟩
  | both _ _ ih ij =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,hj⟩ := ij
    obtain ⟨g,hg,he⟩ := hk.higher (le_max_left k j)
    obtain ⟨r,hr,hu⟩ := hj.higher (le_max_right k j)
    obtain ⟨f,hf,hh⟩ := compileTest (X := jump^[max k j] X)
      (Primrec.list_cons.comp (hg.pair (Primrec.const true)) (singlePR hr true))
    exact ⟨max k j + 1,f,hf,fun a => by
      rw [Function.iterate_succ_apply',← hh]; simp [Answers,he,hu]⟩
  | proj _ ih =>
    obtain ⟨k,g,hg,he⟩ := ih
    obtain ⟨f,hf,hh⟩ := compileBlock (X := jump^[k] X) (singlePR hg true)
    exact ⟨k+1,f,hf,fun a => by rw [Function.iterate_succ_apply',← hh]; simp [Answers,he]⟩

theorem arith_iff : ArithLe X Y ↔ Ar Y (fun n => n ∈ X) := by
  constructor
  · rintro ⟨d,f,_,hf,_,he,_⟩
    exact ((arJump (arIter (X := Y) d)).sub hf).congr fun n => (he n).symm
  · intro h
    obtain ⟨j,hj⟩ := h.level
    obtain ⟨k,hk⟩ := h.neg.level
    obtain ⟨f,hf,he⟩ := hj.higher (Nat.le_succ_of_le (le_max_left j k))
    obtain ⟨g,hg,hu⟩ := hk.higher (Nat.le_succ_of_le (le_max_right j k))
    rw [Function.iterate_succ_apply'] at he hu
    exact ⟨max j k,f,g,hf,hg,he,hu⟩


/-- An index consists of a jump level and a program for the query. -/
def Test (X : Set ℕ) (e : ℕ) (a : α) : Prop :=
  ∃ t n : ℕ, Code.evaln t (ofNat Code e.unpair.2) (encode a) = some n ∧
    n ∈ jump^[e.unpair.1] X

theorem Ar.index (h : Ar X p) : ∃ e, ∀ a, p a ↔ Test X e a := by
  obtain ⟨d,f,hf,he⟩ := h.level
  obtain ⟨c,hc⟩ := program hf
  refine ⟨Nat.pair d (encode c), fun a => ?_⟩
  simp only [he,Test,Nat.unpair_pair,ofNat_encode]
  constructor
  · intro hh
    obtain ⟨t,ht⟩ := (hc a (f a)).2 rfl
    exact ⟨t,f a,ht,hh⟩
  · rintro ⟨t,n,ht,hn⟩
    rwa [(hc a n).1 ⟨t,ht⟩] at hn

theorem omega_pair (d n : ℕ) : Nat.pair d n ∈ omegaJump X ↔ n ∈ jump^[d] X := by
  simp [omegaJump]

theorem arTest (e : ℕ) : Ar X (Test X e (α := α)) := by
  unfold Test
  apply Ar.ex
  apply Ar.ex
  exact (arEq (Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.fst).pair (Primrec.const _)).pair
      (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))))
        (Primrec.option_some.comp Primrec.snd)).both ((arIter _).sub Primrec.snd)

theorem arTests : Ar (omegaJump X) (fun z : ℕ × α => Test X z.1 z.2) := by
  simp only [Test,← omega_pair]
  apply Ar.ex
  apply Ar.ex
  have hi := Primrec.unpair.comp (Primrec.fst.comp (Primrec.fst.comp
    (Primrec.fst (α := (ℕ × α) × ℕ) (β := ℕ))))
  exact (arEq (Code.primrec_evaln.comp
    (((Primrec.snd.comp Primrec.fst).pair ((Primrec.ofNat Code).comp (Primrec.snd.comp hi))).pair
      (Primrec.encode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
        (Primrec.option_some.comp Primrec.snd)).both
          (Ar.ask.sub (Primrec₂.natPair.comp (Primrec.fst.comp hi) Primrec.snd))

abbrev A : Set ℕ := omegaJump ∅

theorem Ar.relativize (hp : Ar X p) (h : Ar Y (fun n => n ∈ X)) : Ar Y p := by
  induction hp with
  | base hh => exact .base hh
  | ask => exact h
  | sub _ hf ih => exact ih.sub hf
  | neg _ ih => exact ih.neg
  | both _ _ ih ij => exact ih.both ij
  | proj _ ih => exact ih.proj

theorem strictBase : ¬ Ar ∅ (fun n => n ∈ A) := by
  intro h
  have hd : Ar A (fun e : ℕ => ¬ Test ∅ e e) :=
    (arTests.sub (Primrec.id.pair Primrec.id)).neg
  obtain ⟨e,he⟩ := (hd.relativize h).index
  exact iff_not_self (he e).symm

theorem Ar.up (hp : Ar ∅ p) : Ar Y p :=
  hp.relativize ((arEq Primrec.id Primrec.id).neg.congr fun n => by simp)

end Logic

section Arith
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

def Fn (X : Set ℕ) (f : α → β) : Prop := Ar X (fun z : α × β => f z.1 = z.2)

variable {f : α → β} {g : α → γ} {r : β → Prop}

theorem fn (hf : Primrec f) : Fn X f :=
  arEq (hf.comp Primrec.fst) Primrec.snd

theorem Fn.sub (hf : Fn X f) {u : γ → α} (hu : Primrec u) :
    Fn X (fun x => f (u x)) := by
  unfold Fn at *
  exact hf.sub ((hu.comp Primrec.fst).pair Primrec.snd)

theorem Fn.use (hf : Fn X f) {P : α → β → Prop}
    (hp : Ar X (fun z : α × β => P z.1 z.2)) :
    Ar X (fun x => P x (f x)) := by
  unfold Fn at hf
  exact (hf.both hp).proj.congr fun _ => by simp

theorem Ar.app (hr : Ar X r) (hf : Fn X f) : Ar X (fun x => r (f x)) :=
  hf.use (P := fun _ b => r b) (hr.sub Primrec.snd)

theorem Fn.pair (hf : Fn X f) (hg : Fn X g) : Fn X (fun a => (f a,g a)) := by
  unfold Fn at *
  exact ((hf.sub (Primrec.fst.pair (Primrec.fst.comp Primrec.snd))).both
    (hg.sub (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))).congr fun z => by
      rw [Prod.mk.injEq]

theorem Fn.comp {h : β → γ} (hh : Fn X h) (hf : Fn X f) :
    Fn X (fun x => h (f x)) := by
  unfold Fn at hh ⊢
  exact hh.app ((hf.sub Primrec.fst).pair (fn Primrec.snd))

theorem Fn.map (hf : Fn X f) {h : β → γ} (hh : Primrec h) :
    Fn X (fun x => h (f x)) := (fn hh).comp hf

theorem Fn.eq {f' : α → β} (hf : Fn X f) (hf' : Fn X f') :
    Ar X (fun x => f x = f' x) :=
  (arEq Primrec.fst Primrec.snd).app (hf.pair hf')

theorem Fn.up (hf : Fn ∅ f) : Fn X f := Ar.up hf

theorem Fn.congr {f' : α → β} (h : Fn X f) (e : ∀ x, f x = f' x) : Fn X f' :=
  funext e ▸ h

theorem Ar.rise {p : α → Prop} (h : Ar X p) : Ar (omegaJump X) p := by
  obtain ⟨e,he⟩ := h.index
  exact (arTests.sub ((Primrec.const e).pair Primrec.id)).congr fun a => (he a).symm

/-- Take the witness with least code whenever one exists. -/
def Best (P : β → Prop) (y : β) : Prop :=
  P y ∧ ∀ z, P z → encode y ≤ encode z

theorem hasBest {P : β → Prop} (h : ∃ y, P y) : ∃ y, Best P y := by
  have a : ∃ n : ℕ, ∃ y, P y ∧ encode y = n := by
    obtain ⟨y,hy⟩ := h
    exact ⟨_,y,hy,rfl⟩
  obtain ⟨y,hy,he⟩ := Nat.find_spec a
  exact ⟨y,hy,fun z hz => he ▸ Nat.find_min' a ⟨z,hz,rfl⟩⟩

theorem Best.unique {P : β → Prop} {y z : β} (hy : Best P y) (hz : Best P z) :
    y = z := encode_injective (Nat.le_antisymm (hy.2 z hz.1) (hz.2 y hy.1))

theorem selectFn {P : α → β → Prop}
    (hp : Ar X (fun z : α × β => P z.1 z.2)) (hex : ∀ x, ∃ y, P x y) :
    ∃ F : α → β, Fn X F ∧ ∀ x, P x (F x) := by
  choose F hF using fun x => hasBest (hex x)
  refine ⟨F,?_,fun x => (hF x).1⟩
  have hb : Ar X (fun z : α × β => Best (P z.1) z.2) := by
    unfold Best
    apply Ar.both hp
    apply Ar.all
    exact (hp.sub ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).imp
      (arLe (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)) (Primrec.encode.comp Primrec.snd))
  exact hb.congr fun z => ⟨fun h => (hF z.1).unique h,fun h => h ▸ hF z.1⟩

def tab (n : ℕ) (u : ℕ → β) : List β := (List.range n).map u

omit [Primcodable β] in
theorem tab_get {n i : ℕ} {u : ℕ → β} {d : β} (h : i < n) :
    (tab n u).getD i d = u i := by
  simp only [tab,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h]
  rfl

def Chain [Inhabited β] (base : α → β → Prop) (step : α → ℕ → β → β → Prop)
    (a : α) (n : ℕ) (b : β) : Prop :=
  ∃ l : List β, base a (l.getD 0 default) ∧
    (∀ i < n, step a i (l.getD i default) (l.getD (i+1) default)) ∧ l.getD n default = b

omit [Primcodable α] [Primcodable β] in
theorem chainIntro [Inhabited β] {base : α → β → Prop} {step : α → ℕ → β → β → Prop}
    {a : α} {u : ℕ → β} (h : base a (u 0)) (hs : ∀ i, step a i (u i) (u (i+1)))
    (n : ℕ) : Chain base step a n (u n) := by
  refine ⟨tab (n+1) u,?_,?_,tab_get (by omega)⟩
  · rwa [tab_get (by omega)]
  · intro i hi
    rw [tab_get (by omega),tab_get (by omega)]
    exact hs i

omit [Primcodable α] [Primcodable β] in
theorem Chain.induct [Inhabited β] {base : α → β → Prop} {step : α → ℕ → β → β → Prop}
    {a : α} {n : ℕ} {b : β} (h : Chain base step a n b) {P : ℕ → β → Prop}
    (h0 : ∀ y, base a y → P 0 y)
    (hs : ∀ i y z, P i y → step a i y z → P (i+1) z) : P n b := by
  obtain ⟨l,hb,hl,rfl⟩ := h
  suffices ∀ i ≤ n, P i (l.getD i default) from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => h0 _ hb
  | succ i ih => exact fun hi => hs i _ _ (ih (by omega)) (hl i hi)

theorem arChain [Inhabited β] {base : α → β → Prop} {step : α → ℕ → β → β → Prop}
    (hb : Ar X (fun z : α × β => base z.1 z.2))
    (hs : Ar X (fun z : α × ℕ × β × β => step z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    Ar X (fun z : (α × ℕ) × β => Chain base step z.1.1 z.1.2 z.2) := by
  unfold Chain
  apply Ar.ex
  have hg := Primrec.list_getD (default : β)
  have hz := Primrec.fst (α := (α × ℕ) × β) (β := List β)
  have ha := Primrec.fst.comp (Primrec.fst.comp hz)
  have hn := Primrec.snd.comp (Primrec.fst.comp hz)
  apply Ar.both (hb.sub (ha.pair (hg.comp Primrec.snd (Primrec.const 0))))
  refine Ar.both ?_ (arEq (hg.comp Primrec.snd hn) (Primrec.snd.comp hz))
  apply Ar.all
  apply Ar.imp (arLt Primrec.snd (hn.comp Primrec.fst))
  exact hs.sub ((ha.comp Primrec.fst).pair (Primrec.snd.pair
    ((hg.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair
      (hg.comp (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)))))

theorem fnRec {u : α → ℕ → β} [Inhabited β] {F : α → ℕ → β → β}
    (hb : Fn X (fun a => u a 0))
    (hs : Fn X (fun z : α × ℕ × β => F z.1 z.2.1 z.2.2))
    (he : ∀ a i, u a (i+1) = F a i (u a i)) : Fn X (fun z : α × ℕ => u z.1 z.2) := by
  have h := arChain (base := fun a b => u a 0 = b)
    (step := fun a i b c => F a i b = c) (X := X) hb (by
      unfold Fn at hs
      exact hs.sub ((Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  apply h.congr
  rintro ⟨⟨a,n⟩,b⟩
  constructor
  · intro hc
    exact hc.induct (P := fun i y => u a i = y) (fun _ h => h)
      (fun i y z h1 h2 => by rw [he,h1]; exact h2)
  · intro eq
    change u a n = b at eq
    subst b
    exact chainIntro (base := fun x b => u x 0 = b) (step := fun x i b c => F x i b = c)
      (a := a) (u := u a) rfl (fun i => (he a i).symm) n


/-- Uniformly handle a sequence of arithmetic predicates. Instead of assuming
a uniform bound on formula complexity, quantify over finite sequences of
indices and check their successive meanings using the arithmetic jump. -/
theorem arSequence {U : ℕ → ℕ → Prop} {op : (ℕ → Prop) → ℕ → Prop}
    (h0 : Ar X (U 0)) (hop : ∀ {P}, Ar X P → Ar X (op P))
    (hu : Ar (omegaJump X) (fun z : ℕ × ℕ => op (Test X z.1) z.2))
    (he : ∀ i, U (i+1) = op (U i)) :
    Ar (omegaJump X) (fun z : ℕ × ℕ => U z.1 z.2) := by
  have ha : ∀ i, Ar X (U i) := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih => rw [he]; exact hop ih
  choose e hu' using fun i => (ha i).index
  let b := fun (_ t : ℕ) => ∀ n : ℕ, U 0 n ↔ Test X t n
  let s := fun (_ _ t v : ℕ) => ∀ n : ℕ, op (Test X t) n ↔ Test X v n
  have hb : Ar (omegaJump X) (fun z : ℕ × ℕ => b z.1 z.2) := by
    unfold b
    apply Ar.all
    exact (h0.rise.sub Primrec.snd).iff
      (arTests.sub ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
  have hs : Ar (omegaJump X) (fun z : ℕ × ℕ × ℕ × ℕ => s z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    unfold s
    apply Ar.all
    have hr := Primrec.snd.comp (Primrec.snd.comp (Primrec.fst
      (α := ℕ × ℕ × ℕ × ℕ) (β := ℕ)))
    exact (hu.sub ((Primrec.fst.comp hr).pair Primrec.snd)).iff
      (arTests.sub ((Primrec.snd.comp hr).pair Primrec.snd))
  have hc := arChain (base := b) (step := s) hb hs
  have hr : Ar (omegaJump X) (fun z : ℕ × ℕ =>
      ∃ t, Chain b s 0 z.1 t ∧ Test X t z.2) := by
    apply Ar.ex
    exact (hc.sub (((Primrec.const 0).pair (Primrec.fst.comp Primrec.fst)).pair
      Primrec.snd)).both (arTests.sub (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  apply hr.congr
  rintro ⟨i,n⟩
  constructor
  · rintro ⟨t,ht,hn⟩
    have eq := ht.induct (P := fun j v => U j = Test X v)
      (fun _ hb' => funext fun x => propext (hb' x))
      (fun j v w hj hs' => by rw [he,hj]; exact funext fun x => propext (hs' x))
    exact (congrFun eq n).mpr hn
  · intro hn
    refine ⟨e i,chainIntro (base := b) (step := s) (a := 0) (u := e) (hu' 0) ?_ i,
      (hu' i n).mp hn⟩
    intro j x
    have eq : U j = Test X (e j) := funext fun y => propext (hu' j y)
    rw [← eq,← he]
    exact hu' _ _

theorem jumpMonoAr (h : Ar Y (fun n => n ∈ X)) :
    Ar (omegaJump Y) (fun n => n ∈ omegaJump X) := by
  have u : Ar (omegaJump Y) (fun z : ℕ × ℕ => z.2 ∈ jump (Test Y z.1)) := by
    change Ar _ (fun z : ℕ × ℕ => ∃ w : Cert, Emits z.2 w ∧
      ∀ q ∈ w.2.2, (Test Y z.1 q.1 ↔ q.2 = true))
    apply Ar.ex
    apply Ar.both (arEmits.sub ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
    apply Ar.all
    apply Ar.imp (arMem Primrec.snd (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp Primrec.fst))))
    exact (arTests.sub ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.fst.comp Primrec.snd))).iff
        (arEq (Primrec.snd.comp Primrec.snd) (Primrec.const true))
  exact (arSequence (U := fun i n => n ∈ jump^[i] X) (op := jump) h
    (fun hh => arJump hh) u (fun i => by rw [Function.iterate_succ_apply']; rfl)).sub Primrec.unpair

def slot (n j : ℕ) : ℕ := Nat.pair n j + 1

theorem slotPR : Primrec₂ slot := Primrec.succ.comp₂ Primrec₂.natPair

def tailOn (P : ℕ → Prop) (n : ℕ) := ∃ m, ∀ j, m ≤ j → P (slot n j)

theorem arLimits {U : ℕ → ℕ → Prop} (h0 : Ar X (U 0))
    (he : ∀ i, U (i+1) = tailOn (U i)) :
    Ar (omegaJump X) (fun z : ℕ × ℕ => U z.1 z.2) := by
  apply arSequence (op := tailOn) h0 _ _ he
  · intro P hp
    unfold tailOn
    apply Ar.ex
    apply Ar.all
    exact (arLe (Primrec.snd.comp Primrec.fst) Primrec.snd).imp
      (hp.sub (slotPR.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
  · unfold tailOn
    apply Ar.ex
    apply Ar.all
    exact (arLe (Primrec.snd.comp Primrec.fst) Primrec.snd).imp
      (arTests.sub ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        (slotPR.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)))

end Arith

section Finite
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

theorem fnTab [Inhabited β] {n : α → ℕ} {u : α → ℕ → β}
    (hn : Fn X n) (hu : Fn X (fun z : α × ℕ => u z.1 z.2)) :
    Fn X (fun a => tab (n a) (u a)) := by
  have h : Ar X (fun z : α × List β => n z.1 = z.2.length ∧
      ∀ i : ℕ, i < z.2.length → u z.1 i = z.2.getD i default) := by
    apply Ar.both ((hn.sub Primrec.fst).eq (fn (Primrec.list_length.comp Primrec.snd)))
    apply Ar.all
    apply Ar.imp (arLt Primrec.snd (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))
    exact (hu.sub ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).eq
      (fn ((Primrec.list_getD default).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  apply h.congr
  rintro ⟨a,l⟩
  change (n a = l.length ∧ ∀ i < l.length, u a i = l.getD i default) ↔ tab (n a) (u a) = l
  constructor
  · rintro ⟨hlen,h⟩
    apply List.ext_getElem (by simp [tab,hlen])
    intro i hi hj
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,
      tab,List.getElem_map,List.getElem_range] using h i hj
  · rintro rfl
    have len : (tab (n a) (u a)).length = n a := by simp [tab]
    exact ⟨len.symm,fun i hi => (tab_get (len ▸ hi)).symm⟩

def mark (n : ℕ) (p : ℕ → Prop) : List Bool := tab (n+1) fun i => decide (p i)

def On (l : List Bool) (i : ℕ) : Prop := l.getD i false = true

theorem mark_on {p : ℕ → Prop} {n i : ℕ} :
    On (mark n p) i ↔ i ≤ n ∧ p i := by
  unfold On mark
  by_cases h : i < n+1
  · rw [tab_get h]
    simp [Nat.lt_succ_iff.mp h]
  · have he : (tab (n+1) (fun i => decide (p i))).length ≤ i := by
      simp only [tab,List.length_map,List.length_range]
      omega
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none he]
    simp [show ¬i ≤ n by omega]

theorem arOn {l : α → List Bool} {j : α → ℕ} (hl : Fn X l) (hj : Fn X j) :
    Ar X (fun x => On (l x) (j x)) :=
  ((hl.pair hj).map (Primrec.list_getD false)).eq (fn (Primrec.const true))

theorem fnMark {n : α → ℕ} {p : α → ℕ → Prop} (hn : Primrec n)
    (hp : Ar X (fun z : α × ℕ => p z.1 z.2)) :
    Fn X (fun a => mark (n a) (p a)) := by
  apply fnTab (u := fun a i => decide (p a i)) (fn (Primrec.succ.comp hn))
  exact ((hp.sub Primrec.fst).iff (arEq Primrec.snd (Primrec.const true))).congr
    fun z => by cases z.2 <;> simp_all

/-- A local rule on tables. To compute the entry at t it only needs entries
at indices up to t on the preceding level. -/
theorem fnLocal [Inhabited β] {u : ℕ → ℕ → β}
    {F : ℕ → (ℕ → β) → ℕ → β}
    (h0 : Fn X (u 0))
    (hf : Fn X (fun z : (ℕ × List β) × ℕ => F z.1.1 (fun i => z.1.2.getD i default) z.2))
    (hl : ∀ i t (p q : ℕ → β), (∀ s ≤ t, p s = q s) → F i p t = F i q t)
    (he : ∀ i, u (i+1) = F i (u i)) : Fn X (fun z : ℕ × ℕ => u z.1 z.2) := by
  let T := fun n i => tab (n+1) (u i)
  let step := fun (n i : ℕ) (l : List β) => tab (n+1) (F i (fun j => l.getD j default))
  have ht : Fn X (fun z : ℕ × ℕ => T z.1 z.2) := by
    apply fnRec (u := T) (F := step)
    · exact fnTab (fn Primrec.succ) (h0.sub Primrec.snd)
    · apply fnTab (u := fun (z : ℕ × ℕ × List β) => F z.2.1 (fun j => z.2.2.getD j default))
        (fn (Primrec.succ.comp Primrec.fst))
      exact hf.sub ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)
    · intro n i
      unfold T step tab
      apply List.map_congr_left
      intro t ht
      have htn := List.mem_range.mp ht
      rw [he]
      exact hl i t _ _ (fun s hs => (tab_get (u := u i) (n := n+1) (by omega)).symm)
  exact (((ht.sub (Primrec.snd.pair Primrec.fst)).pair (fn Primrec.snd)).map
    (Primrec.list_getD default)).congr fun z => tab_get (Nat.lt_succ_self _)

def target (i : ℕ) : ℕ := tag^[i - i.unpair.1] i.unpair.2

theorem targetPR : Primrec target :=
  Primrec.nat_iterate (h := fun _ => tag)
    (Primrec.nat_sub.comp Primrec.id (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair) (tagPR.comp Primrec.snd)

theorem target_spec (i : ℕ) : target i ∈ jump^[i] A ↔ i ∈ omegaJump A := by
  have lift (d j n : ℕ) : tag^[d] n ∈ jump^[d+j] A ↔ n ∈ jump^[j] A := by
    induction d with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_add,Function.iterate_succ_apply',Function.iterate_succ_apply',tag_iff,ih]
  have h := lift (i - i.unpair.1) i.unpair.1 i.unpair.2
  rw [Nat.sub_add_cancel (Nat.unpair_left_le i)] at h
  exact h

end Finite

section Stages
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/- True stages for iterated jumps.

Each row records the trusted range, the estimated positive bits, and the
earlier stages still believed at a particular stage. A fresh positive bit at
n shortens the trusted range to at most n, except that we always make a guess
at the one designated bit. -/
abbrev Row := List Bool × List Bool × List Bool
abbrev View := ℕ → Row

def Live (P : View) (t n : ℕ) := On (P t).1 n
def Bit (P : View) (t n : ℕ) := On (P t).2.1 n
def Below (P : View) (s t : ℕ) := On (P t).2.2 s

def Probe (r : ℕ) (P : View) (t n : ℕ) : Prop :=
  n ≤ max r t ∧ ∃ w : Cert, encode w ≤ t ∧ Emits n w ∧
    ∀ q ∈ w.2.2, Live P t q.1 ∧ (Bit P t q.1 ↔ q.2 = true)

def Fresh (r : ℕ) (P : View) (t n : ℕ) : Prop :=
  Probe r P t n ∧ ¬ ∃ s, s < t ∧ Below P s t ∧ Probe r P s n

def Guard (r : ℕ) (P : View) (t n : ℕ) : Prop :=
  n ≤ r ∨ (n ≤ t ∧ ∀ m, m < n → ¬ Fresh r P t m)

def NextRel (r : ℕ) (P : View) (s t : ℕ) : Prop :=
  Below P s t ∧ ∀ n, Guard r P s n → (Probe r P s n ↔ Probe r P t n)

def startRow (t : ℕ) : Row :=
  (mark t (fun _ => True),mark t (fun n => n ∈ A),mark t (fun _ => True))

def advance (i : ℕ) (P : View) (t : ℕ) : Row :=
  let r := target (i+1)
  (mark (max r t) (Guard r P t), mark (max r t) (Probe r P t),
    mark t (fun s => NextRel r P s t))

def stages : ℕ → View
  | 0 => startRow
  | i+1 => advance i (stages i)

def prior (i s t : ℕ) := Below (stages i) s t
def liveAt (i t n : ℕ) := Live (stages i) t n
def guess (i t n : ℕ) := Bit (stages i) t n
def key (i t : ℕ) := guess i t (target i)

theorem zeroPrior (s t : ℕ) : prior 0 s t ↔ s ≤ t := by
  simp [prior,Below,stages,startRow,mark_on]

theorem zeroLive (t n : ℕ) : liveAt 0 t n ↔ n ≤ t := by
  simp [liveAt,Live,stages,startRow,mark_on]

theorem zeroGuess (t n : ℕ) : guess 0 t n ↔ n ≤ t ∧ n ∈ A := by
  simp [guess,Bit,stages,startRow,mark_on]

theorem prior_le {i s t : ℕ} (h : prior i s t) : s ≤ t := by
  cases i with
  | zero => exact (zeroPrior s t).mp h
  | succ i =>
    change On (mark t _) s at h
    exact (mark_on.mp h).1

theorem nextPrior (i s t : ℕ) : prior (i+1) s t ↔ NextRel (target (i+1)) (stages i) s t := by
  change On (mark t _) s ↔ _
  rw [mark_on]
  exact and_iff_right_of_imp fun h => prior_le (i := i) h.1

theorem nextLive (i t n : ℕ) : liveAt (i+1) t n ↔ Guard (target (i+1)) (stages i) t n := by
  change On (mark (max (target (i+1)) t) _) n ↔ _
  rw [mark_on]
  apply and_iff_right_of_imp
  rintro (h|h)
  · exact le_max_of_le_left h
  · exact le_max_of_le_right h.1

theorem nextGuess (i t n : ℕ) : guess (i+1) t n ↔ Probe (target (i+1)) (stages i) t n := by
  change On (mark (max (target (i+1)) t) _) n ↔ _
  rw [mark_on]
  exact and_iff_right_of_imp fun h => h.1

theorem liveKey (i t : ℕ) : liveAt i t (target i) := by
  cases i with
  | zero => exact (zeroLive _ _).2 (show 0 ≤ t from Nat.zero_le t)
  | succ i => exact (nextLive i t _).2 (Or.inl le_rfl)

theorem prior_down_one {i s t : ℕ} (h : prior (i+1) s t) : prior i s t :=
  ((nextPrior i s t).1 h).1

theorem prior_down {i j s t : ℕ} (h : prior j s t) (hij : i ≤ j) : prior i s t := by
  induction j,hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => exact ih (prior_down_one h)

theorem prior_self (i t : ℕ) : prior i t t := by
  induction i with
  | zero => exact (zeroPrior _ _).2 le_rfl
  | succ i ih => exact (nextPrior _ _ _).2 ⟨ih, fun _ _ => .rfl⟩

theorem prior_eq {i s t n : ℕ} (h : prior i s t) (hn : liveAt i s n) :
    guess i s n ↔ guess i t n := by
  cases i with
  | zero =>
    rw [zeroGuess,zeroGuess,and_iff_right ((zeroLive _ _).1 hn),
      and_iff_right (Nat.le_trans ((zeroLive _ _).1 hn) (prior_le h))]
  | succ i =>
    rw [nextGuess,nextGuess]
    exact ((nextPrior _ _ _).1 h).2 n ((nextLive _ _ _).1 hn)

theorem key_eq {i s t : ℕ} (h : prior i s t) : key i s ↔ key i t :=
  prior_eq h (liveKey i s)

theorem live_mono {i s t n : ℕ} (h : prior i s t) (hn : liveAt i s n) :
    liveAt i t n := by
  rcases (prior_le h).eq_or_lt with rfl|hlt
  · exact hn
  cases i with
  | zero => exact (zeroLive _ _).2 (Nat.le_trans ((zeroLive _ _).1 hn) hlt.le)
  | succ i =>
    rw [nextLive] at hn ⊢
    rcases hn with hr | ⟨hs,ha⟩
    · exact Or.inl hr
    refine Or.inr ⟨Nat.le_trans hs hlt.le,fun m hm hf => ?_⟩
    have g : Guard (target (i+1)) (stages i) s m :=
      Or.inr ⟨Nat.le_trans hm.le hs,fun j hj => ha j (Nat.lt_trans hj hm)⟩
    exact hf.2 ⟨s,hlt,prior_down_one h,(((nextPrior _ _ _).1 h).2 m g).2 hf.1⟩

theorem probe_mono {i s t r n : ℕ} (h : prior i s t) (hp : Probe r (stages i) s n) :
    Probe r (stages i) t n := by
  obtain ⟨hn,w,hw,he,ha⟩ := hp
  refine ⟨le_trans hn (max_le_max_left _ (prior_le h)),w,le_trans hw (prior_le h),he,?_⟩
  intro q hq
  obtain ⟨hl,hb⟩ := ha q hq
  exact ⟨live_mono h hl, (prior_eq h hl).symm.trans hb⟩

theorem prior_trans {i s t u : ℕ} (h : prior i s t) (g : prior i t u) :
    prior i s u := by
  induction i with
  | zero => exact (zeroPrior _ _).2 (le_trans (prior_le h) (prior_le g))
  | succ i ih =>
    refine (nextPrior _ _ _).2 ⟨ih (prior_down_one h) (prior_down_one g),fun n hn => ?_⟩
    have hl := live_mono h ((nextLive _ _ _).2 hn)
    exact (((nextPrior _ _ _).1 h).2 n hn).trans
      (((nextPrior _ _ _).1 g).2 n ((nextLive _ _ _).1 hl))

/-- A restraint at level i+1 remains in force along the intermediate
level i stages of the path. -/
theorem prior_between {i s t u : ℕ} (h : prior (i+1) s u)
    (hs : prior i s t) (ht : prior i t u) : prior (i+1) s t := by
  refine (nextPrior _ _ _).2 ⟨hs,fun n hn => ⟨probe_mono hs,fun g => ?_⟩⟩
  exact (((nextPrior _ _ _).1 h).2 n hn).2 (probe_mono ht g)

theorem prior_tree {i s t u : ℕ} (h : prior i s u) (g : prior i t u) (le : s ≤ t) :
    prior i s t := by
  induction i with
  | zero => exact (zeroPrior _ _).2 le
  | succ i ih =>
    exact prior_between h (ih (prior_down_one h) (prior_down_one g)) (prior_down_one g)


def TrueAt : ℕ → ℕ → Prop
  | 0,_ => True
  | i+1,t => TrueAt i t ∧
    ∀ n, liveAt (i+1) t n → (guess (i+1) t n ↔ n ∈ jump^[i+1] A)

theorem TrueAt.down {i j t : ℕ} (h : TrueAt j t) (hij : i ≤ j) : TrueAt i t := by
  induction j,hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih => rw [TrueAt] at h; exact ih h.1

theorem TrueAt.correct {i t : ℕ} (h : TrueAt i t) (n : ℕ) (hn : liveAt i t n) :
    guess i t n ↔ n ∈ jump^[i] A := by
  cases i with
  | zero => rw [zeroGuess,and_iff_right ((zeroLive t n).1 hn)]; rfl
  | succ i => rw [TrueAt] at h; exact h.2 n hn

theorem TrueAt.before {i s t : ℕ} (h : TrueAt i t) (g : prior i s t) : TrueAt i s := by
  induction i with
  | zero => exact True.intro
  | succ i ih =>
    rw [TrueAt]
    exact ⟨ih (h.down (Nat.le_succ _)) (prior_down_one g),
      fun n hn => (prior_eq g hn).trans (h.correct n (live_mono g hn))⟩

theorem TrueAt.chain {i s t : ℕ} (h : TrueAt i s) (g : TrueAt i t) (hst : s ≤ t) :
    prior i s t := by
  induction i with
  | zero => exact (zeroPrior _ _).2 hst
  | succ i ih =>
    have hp := ih (h.down (Nat.le_succ _)) (g.down (Nat.le_succ _))
    refine (nextPrior _ _ _).2 ⟨hp,fun n hn => ?_⟩
    have hls := (nextLive _ _ _).2 hn
    have hlt : liveAt (i+1) t n := by
      rw [nextLive]
      rcases hn with hr | ⟨hn,ha⟩
      · exact Or.inl hr
      refine Or.inr ⟨le_trans hn hst,fun m hm hf => ?_⟩
      rcases hst.eq_or_lt with rfl|lt
      · exact ha m hm hf
      have hms : liveAt (i+1) s m := (nextLive _ _ _).2
        (Or.inr ⟨le_trans hm.le hn, fun v hv => ha v (lt_trans hv hm)⟩)
      have hmtrue : m ∈ jump^[i+1] A := by
        obtain ⟨_,w,_,he,ha'⟩ := hf.1
        rw [Function.iterate_succ_apply']
        exact ⟨w,he,fun q hq =>
          ((g.down (Nat.le_succ _)).correct _ (ha' q hq).1).symm.trans (ha' q hq).2⟩
      exact hf.2 ⟨s,lt,hp,(nextGuess _ _ _).1 ((h.correct _ hms).2 hmtrue)⟩
    rw [← nextGuess i s n,← nextGuess i t n]
    exact (h.correct n hls).trans (g.correct n hlt).symm

def Ample (i : ℕ) : Prop :=
  ∀ b, ∃ t, TrueAt i t ∧ b ≤ t ∧ ∀ n ≤ b, liveAt i t n

theorem TrueAt.sound {i t r n : ℕ} (ht : TrueAt i t) (h : Probe r (stages i) t n) :
    n ∈ jump^[i+1] A := by
  obtain ⟨_,w,_,he,ha⟩ := h
  rw [Function.iterate_succ_apply']
  exact ⟨w,he,fun q hq => (ht.correct _ (ha q hq).1).symm.trans (ha q hq).2⟩

theorem probe_complete {i r n : ℕ} (ha : Ample i) (hn : n ∈ jump^[i+1] A) :
    ∃ t, TrueAt i t ∧ Probe r (stages i) t n := by
  rw [Function.iterate_succ_apply'] at hn
  obtain ⟨w,he,hw⟩ := hn
  have hb (l : Questions) : ∃ m : ℕ, ∀ q ∈ l, q.1 ≤ m := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons q l ih =>
      obtain ⟨m,hm⟩ := ih
      refine ⟨max q.1 m, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl|h
      · exact le_max_left _ _
      · exact le_max_of_le_right (hm x h)
  obtain ⟨m,hm⟩ := hb w.2.2
  obtain ⟨t,ht,hb,hl⟩ := ha (max m (max n (encode w)))
  refine ⟨t,ht,le_max_of_le_right (by omega),w,by omega,he,fun q hq => ?_⟩
  have hq' := hl q.1 (le_max_of_le_left (hm q hq))
  exact ⟨hq',(ht.correct q.1 hq').trans (hw q hq)⟩

theorem probe_finite {i : ℕ} (ha : Ample i) (r b : ℕ) :
    ∃ s, TrueAt i s ∧ ∀ n ≤ b, n ∈ jump^[i+1] A → Probe r (stages i) s n := by
  have one (n : ℕ) : ∃ t, TrueAt i t ∧ (n ∈ jump^[i+1] A → Probe r (stages i) t n) := by
    by_cases hn : n ∈ jump^[i+1] A
    · obtain ⟨t,h,hp⟩ := probe_complete (r := r) ha hn
      exact ⟨t,h,fun _ => hp⟩
    · obtain ⟨t,h,_⟩ := ha 0
      exact ⟨t,h,fun hh => (hn hh).elim⟩
  induction b with
  | zero =>
    obtain ⟨t,h,hp⟩ := one 0
    exact ⟨t,h,fun n hn => (Nat.eq_zero_of_le_zero hn).symm ▸ hp⟩
  | succ b ih =>
    obtain ⟨s,hs,hp⟩ := ih
    obtain ⟨t,ht,hq⟩ := one (b+1)
    obtain ⟨u,hu,hle,_⟩ := ha (max s t)
    refine ⟨u,hu,fun n hn hh => ?_⟩
    rcases hn.eq_or_lt with rfl|lt
    · exact probe_mono (ht.chain hu (by omega)) (hq hh)
    · exact probe_mono (hs.chain hu (by omega)) (hp n (by omega) hh)

/-- If the current guess misses some true bit, take the least one missed
and go to the first parent stage that sees it. The fresh bit there caps
the range of assertions that must be correct. -/
theorem ample_succ {i : ℕ} (ha : Ample i) : Ample (i+1) := by
  intro b
  let r := target (i+1)
  obtain ⟨v,hv,hf⟩ := probe_finite ha r (max r b)
  obtain ⟨s,hs,hbs,_⟩ := ha (max b (v+1))
  have hvs := hv.chain hs (by omega)
  have wide (t : ℕ) (ht : TrueAt i t) (le : s ≤ t) :
      ∀ n ≤ b, liveAt (i+1) t n := by
    intro n hn
    rw [nextLive]
    refine Or.inr ⟨by omega,fun m hm hm' => ?_⟩
    exact hm'.2 ⟨v,by omega,hv.chain ht (by omega),
      hf m (by omega) (ht.sound hm'.1)⟩
  let bad := fun n => n ∈ jump^[i+1] A ∧ ¬ Probe r (stages i) s n
  by_cases hbad : ∃ n, bad n
  · let m := Nat.find hbad
    have hm : bad m := Nat.find_spec hbad
    have hr : r < m := by
      by_contra! hn
      exact hm.2 (probe_mono hvs (hf _ (le_max_of_le_left hn) hm.1))
    have hex := probe_complete (r := r) ha hm.1
    let t := Nat.find hex
    obtain ⟨ht,hpt⟩ : TrueAt i t ∧ Probe r (stages i) t m := Nat.find_spec hex
    have hst : s ≤ t := by
      by_contra! hlt
      exact hm.2 (probe_mono (ht.chain hs hlt.le) hpt)
    have fresh : Fresh r (stages i) t m := by
      refine ⟨hpt,?_⟩
      rintro ⟨u,hlt,hu,hpu⟩
      exact Nat.find_min hex hlt ⟨ht.before hu,hpu⟩
    refine ⟨t,?_,by omega,wide _ ht hst⟩
    rw [TrueAt]
    refine ⟨ht,fun n hn => ?_⟩
    rw [nextGuess]
    refine ⟨ht.sound,fun htrue => ?_⟩
    have hnm : n ≤ m := by
      rcases (nextLive _ _ _).1 hn with h | h
      · exact le_trans h hr.le
      · exact le_of_not_gt fun hlt => h.2 m hlt fresh
    rcases hnm.eq_or_lt with rfl|h
    · exact hpt
    · apply probe_mono (hs.chain ht hst)
      exact of_not_not fun hh => Nat.find_min hbad h ⟨htrue,hh⟩
  · refine ⟨s,?_,by omega,wide _ hs le_rfl⟩
    rw [TrueAt]
    refine ⟨hs,fun n _ => ?_⟩
    rw [nextGuess]
    exact ⟨hs.sound,fun htrue => of_not_not fun hh => hbad ⟨n,htrue,hh⟩⟩

theorem ample (i : ℕ) : Ample i := by
  induction i with
  | zero => exact fun b => ⟨b,True.intro,le_rfl,fun n h => (zeroLive _ _).2 h⟩
  | succ _ ih => exact ample_succ ih

theorem key_true {i t : ℕ} (h : TrueAt i t) : key i t ↔ i ∈ omegaJump A :=
  (h.correct _ (liveKey i t)).trans (target_spec i)

end Stages

section Control
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

abbrev Board := ℕ × List Row
def rows (a : Board) : View := fun t => a.2.getD t default
def aim (a : Board) := target (a.1 + 1)

theorem aimPR : Primrec aim := targetPR.comp (Primrec.succ.comp Primrec.fst)

theorem arBelow : Ar X (fun z : Board × ℕ × ℕ => Below (rows z.1) z.2.1 z.2.2) := by
  have hp := (Primrec.list_getD (default : Row)).comp
    (Primrec.snd.comp (Primrec.fst (α := Board) (β := ℕ × ℕ))) (Primrec.snd.comp Primrec.snd)
  exact arOn (fn (Primrec.snd.comp (Primrec.snd.comp hp))) (fn (Primrec.fst.comp Primrec.snd))

theorem arProbe : Ar X (fun z : Board × ℕ × ℕ => Probe (aim z.1) (rows z.1) z.2.1 z.2.2) := by
  unfold Probe
  have ha := Primrec.fst (α := Board) (β := ℕ × ℕ)
  have ht := Primrec.fst.comp (Primrec.snd (α := Board) (β := ℕ × ℕ))
  have hn := Primrec.snd.comp (Primrec.snd (α := Board) (β := ℕ × ℕ))
  apply Ar.both (arLe hn (Primrec.nat_max.comp (aimPR.comp ha) ht))
  apply Ar.ex
  apply Ar.both (arLe (Primrec.encode.comp Primrec.snd) (ht.comp Primrec.fst))
  apply Ar.both (arEmits.sub ((hn.comp Primrec.fst).pair Primrec.snd))
  apply Ar.all
  apply Ar.imp (arMem Primrec.snd (Primrec.snd.comp (Primrec.snd.comp
    (Primrec.snd.comp Primrec.fst))))
  have hz := Primrec.fst.comp (Primrec.fst (α := (Board × ℕ × ℕ) × Cert) (β := ℕ × Bool))
  have hp := (Primrec.list_getD (default : Row)).comp
    ((Primrec.snd.comp ha).comp hz) (ht.comp hz)
  exact (arOn (fn (Primrec.fst.comp hp)) (fn (Primrec.fst.comp Primrec.snd))).both
    ((arOn (fn (Primrec.fst.comp (Primrec.snd.comp hp)))
      (fn (Primrec.fst.comp Primrec.snd))).iff (arEq (Primrec.snd.comp Primrec.snd)
        (Primrec.const true)))

theorem arFresh : Ar X (fun z : Board × ℕ × ℕ => Fresh (aim z.1) (rows z.1) z.2.1 z.2.2) := by
  unfold Fresh
  apply Ar.both arProbe
  apply Ar.neg
  apply Ar.ex
  have hz := Primrec.fst (α := Board × ℕ × ℕ) (β := ℕ)
  have ha := Primrec.fst.comp hz
  have ht := Primrec.fst.comp (Primrec.snd.comp hz)
  have hn := Primrec.snd.comp (Primrec.snd.comp hz)
  exact (arLt Primrec.snd ht).both
    ((arBelow.sub (ha.pair (Primrec.snd.pair ht))).both
      (arProbe.sub (ha.pair (Primrec.snd.pair hn))))

theorem arGuard : Ar X (fun z : Board × ℕ × ℕ => Guard (aim z.1) (rows z.1) z.2.1 z.2.2) := by
  unfold Guard
  have hn := Primrec.snd.comp (Primrec.snd (α := Board) (β := ℕ × ℕ))
  have ht := Primrec.fst.comp (Primrec.snd (α := Board) (β := ℕ × ℕ))
  apply Ar.disj (arLe hn (aimPR.comp Primrec.fst))
  apply Ar.both (arLe hn ht)
  apply Ar.all
  exact (arLt Primrec.snd (hn.comp Primrec.fst)).imp (arFresh.neg.sub
    ((Primrec.fst.comp Primrec.fst).pair ((ht.comp Primrec.fst).pair Primrec.snd)))

theorem arNext : Ar X (fun z : Board × ℕ × ℕ => NextRel (aim z.1) (rows z.1) z.2.1 z.2.2) := by
  unfold NextRel
  apply Ar.both arBelow
  apply Ar.all
  have hz := Primrec.fst (α := Board × ℕ × ℕ) (β := ℕ)
  have ha := Primrec.fst.comp hz
  have hs := ha.pair ((Primrec.fst.comp (Primrec.snd.comp hz)).pair Primrec.snd)
  have ht := ha.pair ((Primrec.snd.comp (Primrec.snd.comp hz)).pair Primrec.snd)
  exact (arGuard.sub hs).imp ((arProbe.sub hs).iff (arProbe.sub ht))

theorem advance_local (i t : ℕ) (P Q : View) (h : ∀ s ≤ t, P s = Q s) :
    advance i P t = advance i Q t := by
  have hp (s : ℕ) (hs : s ≤ t) : Probe (target (i+1)) P s = Probe (target (i+1)) Q s := by
    unfold Probe Live Bit
    simp only [h s hs]
  have hf (s : ℕ) (hs : s ≤ t) : Fresh (target (i+1)) P s = Fresh (target (i+1)) Q s := by
    funext n
    unfold Fresh Below
    rw [hp s hs,h s hs]
    apply propext
    apply and_congr_right
    intro _
    apply not_congr
    apply exists_congr
    intro u
    apply and_congr_right
    intro hu
    rw [hp u (by omega)]
  have hg (s : ℕ) (hs : s ≤ t) : Guard (target (i+1)) P s = Guard (target (i+1)) Q s := by
    unfold Guard
    simp only [hf s hs]
  unfold advance
  dsimp only
  rw [hp t le_rfl,hg t le_rfl]
  congr 2
  unfold mark tab
  apply List.map_congr_left
  intro s hs
  have hle : s ≤ t := Nat.lt_succ_iff.mp (List.mem_range.mp hs)
  simp only [NextRel,Below,h t le_rfl,hp s hle,hp t le_rfl,hg s hle]
  congr 1

theorem stagesFn : Fn A (fun z : ℕ × ℕ => stages z.1 z.2) := by
  apply fnLocal (u := stages) (F := advance) _ _ advance_local (fun _ => rfl)
  · have h : Fn A (fun t : ℕ => mark t (fun _ => True)) :=
      fnMark Primrec.id ((arEq Primrec.id Primrec.id).congr (fun _ => by simp))
    exact h.pair ((fnMark Primrec.id (Ar.ask.sub Primrec.snd)).pair h)
  · have ha := Primrec.fst (α := Board) (β := ℕ)
    have hm := Primrec.nat_max.comp (aimPR.comp ha) Primrec.snd
    have hz := Primrec.fst (α := Board × ℕ) (β := ℕ)
    have hab := (ha.comp hz).pair ((Primrec.snd.comp hz).pair Primrec.snd)
    have hba := (ha.comp hz).pair (Primrec.snd.pair (Primrec.snd.comp hz))
    exact (fnMark hm (arGuard.sub hab)).pair
      ((fnMark hm (arProbe.sub hab)).pair (fnMark Primrec.snd (arNext.sub hba)))

theorem arPrior : Ar A (fun z : ℕ × ℕ × ℕ => prior z.1 z.2.1 z.2.2) :=
  arOn ((stagesFn.sub (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))).map
    (Primrec.snd.comp Primrec.snd)) (fn (Primrec.fst.comp Primrec.snd))

theorem arKey : Ar A (fun z : ℕ × ℕ => key z.1 z.2) :=
  arOn (stagesFn.map (Primrec.fst.comp Primrec.snd)) (fn (targetPR.comp Primrec.fst))

end Control

section Conditions
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/- Finite conditions. A cell (i,n,b,m) specifies the bit b in position n
of level i. When i is positive it also fixes the tail starting at m of
column n in level i-1. In particular it puts no bound on the exceptions
one level further down. -/
abbrev Cell := ℕ × ℕ × Bool × ℕ
abbrev Cond := List Cell
def lev (a : Cell) := a.1
def pos (a : Cell) := a.2.1
def val (a : Cell) := a.2.2.1
def bar (a : Cell) := a.2.2.2

def Forces (a : Cell) (i n : ℕ) : Prop :=
  lev a = i + 1 ∧ ∃ j, n = slot (pos a) j ∧ bar a ≤ j

def Compatible (a b : Cell) : Prop :=
  (lev a = lev b → pos a = pos b → a = b) ∧
  (Forces a (lev b) (pos b) → val a = val b)

def Good (p : Cond) := ∀ a ∈ p, ∀ b ∈ p, Compatible a b
def Low (k : ℕ) (p : Cond) := ∀ a ∈ p, lev a ≤ k
def Holds (W : Cell → Prop) (p : Cond) := ∀ a ∈ p, W a
def Cover (p : Cond) (i n : ℕ) := ∃ a ∈ p, lev a = i ∧ pos a = n

def Seeded (t : ℕ) (p : Cond) : Prop :=
  ∀ a ∈ p, pos a = 0 → (val a = true ↔ key (lev a) t)

def Ready (t : ℕ) (p : Cond) : Prop :=
  Good p ∧ Low t p ∧ Seeded t p ∧ ∀ i ≤ t, ∀ n ≤ t, Cover p i n

theorem levPR : Primrec lev := Primrec.fst
theorem posPR : Primrec pos := Primrec.fst.comp Primrec.snd
theorem valPR : Primrec val := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
theorem barPR : Primrec bar := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

theorem arForces : Ar X (fun z : Cell × ℕ × ℕ => Forces z.1 z.2.1 z.2.2) := by
  unfold Forces
  apply Ar.both (arEq (levPR.comp Primrec.fst)
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
  apply Ar.ex
  exact (arEq (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    (slotPR.comp (posPR.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).both
    (arLe (barPR.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)

theorem arCompatible : Ar X (fun z : Cell × Cell => Compatible z.1 z.2) :=
  ((arEq (levPR.comp Primrec.fst) (levPR.comp Primrec.snd)).imp
    ((arEq (posPR.comp Primrec.fst) (posPR.comp Primrec.snd)).imp
      (arEq Primrec.fst Primrec.snd))).both
    ((arForces.sub (Primrec.fst.pair ((levPR.comp Primrec.snd).pair
      (posPR.comp Primrec.snd)))).imp
      (arEq (valPR.comp Primrec.fst) (valPR.comp Primrec.snd)))

theorem arGood : Ar X Good := by
  unfold Good
  apply Ar.all
  apply Ar.imp (arMem Primrec.snd Primrec.fst)
  apply Ar.all
  exact (arMem Primrec.snd (Primrec.fst.comp Primrec.fst)).imp
    (arCompatible.sub ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))

theorem arLow : Ar X (fun z : ℕ × Cond => Low z.1 z.2) := by
  unfold Low
  apply Ar.all
  exact (arMem Primrec.snd (Primrec.snd.comp Primrec.fst)).imp
    (arLe (levPR.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))

theorem arSubset : Ar X (fun z : Cond × Cond => z.1 ⊆ z.2) := by
  change Ar X (fun z : Cond × Cond => ∀ ⦃a : Cell⦄, a ∈ z.1 → a ∈ z.2)
  apply Ar.all
  exact (arMem Primrec.snd (Primrec.fst.comp Primrec.fst)).imp
    (arMem Primrec.snd (Primrec.snd.comp Primrec.fst))

theorem arCover : Ar X (fun z : Cond × ℕ × ℕ => Cover z.1 z.2.1 z.2.2) := by
  unfold Cover
  apply Ar.ex
  exact (arMem Primrec.snd (Primrec.fst.comp Primrec.fst)).both
    ((arEq (levPR.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).both
      (arEq (posPR.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))

theorem arReady : Ar A (fun z : ℕ × Cond => Ready z.1 z.2) := by
  unfold Ready Seeded
  apply Ar.both (arGood.sub Primrec.snd)
  apply Ar.both arLow
  apply Ar.both
  · apply Ar.all
    apply Ar.imp (arMem Primrec.snd (Primrec.snd.comp Primrec.fst))
    exact (arEq (posPR.comp Primrec.snd) (Primrec.const 0)).imp
      ((arEq (valPR.comp Primrec.snd) (Primrec.const true)).iff
        (arKey.sub ((levPR.comp Primrec.snd).pair (Primrec.fst.comp Primrec.fst))))
  · apply Ar.all
    apply Ar.imp (arLe Primrec.snd (Primrec.fst.comp Primrec.fst))
    apply Ar.all
    exact (arLe Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).imp
      (arCover.sub ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))

theorem slot_inj {i j i' j' : ℕ} (h : slot i j = slot i' j') : i = i' ∧ j = j' := by
  have he := congrArg Nat.unpair (Nat.succ.inj h)
  simpa using he

theorem slot_gt (i j : ℕ) : j < slot i j := Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem slot_ne_zero (i j : ℕ) : slot i j ≠ 0 := Nat.succ_ne_zero _

theorem good_sub {p q : Cond} (h : Good q) (s : p ⊆ q) : Good p :=
  fun a ha b hb => h a (s ha) b (s hb)

theorem finiteBound (p : Cond) : ∃ m, ∀ a ∈ p, pos a ≤ m := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | cons a p ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max (pos a) m,fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left _ _
    · exact le_max_of_le_right (hm x h)

theorem canAssign {t i n : ℕ} {p : Cond} (h : Good p) :
    ∃ b : Bool, (n = 0 → (b = true ↔ key i t)) ∧
      ∀ a ∈ p, Forces a i n → val a = b := by
  by_cases hex : ∃ a ∈ p, Forces a i n
  · obtain ⟨a,ha,hl,j,he,_⟩ := hex
    refine ⟨val a,fun hn => (slot_ne_zero _ _ (he.symm.trans hn)).elim,?_⟩
    rintro c hc ⟨hl',k,he',_⟩
    have hpos := (slot_inj (he'.symm.trans he)).1
    rw [(h c hc a ha).1 (hl'.trans hl.symm) hpos]
  · exact ⟨decide (key i t),fun _ => decide_eq_true_iff,fun a ha h => (hex ⟨a,ha,h⟩).elim⟩

def Valid (t : ℕ) (p : Cond) := Good p ∧ Low t p ∧ Seeded t p

theorem fillOne {t i : ℕ} {p : Cond} (hp : Valid t p) (hi : i ≤ t) (n : ℕ) :
    ∃ q : Cond, p ⊆ q ∧ Valid t q ∧ Cover q i n := by
  by_cases h : Cover p i n
  · exact ⟨p,fun _ h => h,hp,h⟩
  obtain ⟨m,hm⟩ := finiteBound p
  obtain ⟨b,hb,hv⟩ := canAssign (t := t) (i := i) (n := n) hp.1
  let a : Cell := (i,n,b,m)
  refine ⟨a::p, List.subset_cons_of_subset _ (fun _ h => h),⟨?_,?_,?_⟩,
    a,List.mem_cons_self,rfl,rfl⟩
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl'|hx <;> rcases List.mem_cons.mp hy with rfl''|hy
    · subst x y
      exact ⟨fun _ _ => rfl,fun _ => rfl⟩
    · subst x
      refine ⟨fun hl he => (h ⟨y,hy,hl.symm,he.symm⟩).elim,?_⟩
      rintro ⟨_,j,hj,hb'⟩
      have hlt := slot_gt (pos a) j
      have hle := hm y hy
      change m ≤ j at hb'
      omega
    · subst y
      exact ⟨fun hl he => (h ⟨x,hx,hl,he⟩).elim,hv x hx⟩
    · exact hp.1 x hx y hy
  · intro x hx
    rcases List.mem_cons.mp hx with rfl'|hx
    · subst x; exact hi
    · exact hp.2.1 x hx
  · intro x hx
    rcases List.mem_cons.mp hx with rfl'|hx
    · subst x; exact hb
    · exact hp.2.2 x hx

theorem fillAll {t : ℕ} {p : Cond} (hp : Valid t p) :
    ∃ q : Cond, p ⊆ q ∧ Ready t q := by
  have aux (l : List (ℕ × ℕ)) : ∃ q : Cond, p ⊆ q ∧ Valid t q ∧
      ∀ x ∈ l, x.1 ≤ t → Cover q x.1 x.2 := by
    induction l with
    | nil => exact ⟨p, fun _ h => h, hp, by simp⟩
    | cons x l ih =>
      obtain ⟨q,hs,hq,hc⟩ := ih
      by_cases hx : x.1 ≤ t
      · obtain ⟨r,hr,hv,ha⟩ := fillOne hq hx x.2
        refine ⟨r,fun _ h => hr (hs h),hv,?_⟩
        intro y hy hle
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ha
        · obtain ⟨a,h1,h2⟩ := hc y hy hle
          exact ⟨a,hr h1,h2⟩
      · refine ⟨q,hs,hq,fun y hy hle => hc y ?_ hle⟩
        rcases List.mem_cons.mp hy with rfl|hy
        · contradiction
        · exact hy
  obtain ⟨q,hq,⟨hg,hl,hs⟩,hc⟩ := aux ((List.range (t+1)).product (List.range (t+1)))
  exact ⟨q,hq,hg,hl,hs,fun i hi n hn => hc (i,n) (by simp; omega) hi⟩

end Conditions

section Requirements
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/- A test can look at finitely many cells up to a fixed level. Meet it,
or make it impossible, so as to disagree with arithmetic truth. -/
def Can (k : ℕ) (p : Cond) (D : Cond → Prop) :=
  ∃ q : Cond, Low k q ∧ D q ∧ Good (p ++ q)

def Has (k : ℕ) (p : Cond) (D : Cond → Prop) :=
  ∃ q : Cond, Low k q ∧ D q ∧ q ⊆ p

def candidate (e n : ℕ) (q : Cond) := Test ∅ e (n,q)

def Defeat (k e : ℕ) (p : Cond) : Prop :=
  ∃ n : ℕ, (n ∉ A ∧ Has k p (candidate e n)) ∨ (n ∈ A ∧ ¬ Can k p (candidate e n))

def Done (t : ℕ) (p : Cond) := Ready t p ∧ ∀ k ≤ t, ∀ e ≤ t, Defeat k e p

theorem arCanFixed (k e : ℕ) (p : Cond) :
    Ar ∅ (fun n => Can k p (candidate e n)) := by
  unfold Can
  apply Ar.ex
  exact (arLow.sub ((Primrec.const k).pair Primrec.snd)).both
    ((arTest e).both (arGood.sub (Primrec.list_append.comp (Primrec.const p) Primrec.snd)))

theorem arDefeat : Ar A (fun z : ℕ × ℕ × Cond => Defeat z.1 z.2.1 z.2.2) := by
  unfold Defeat Has Can
  apply Ar.ex
  have hz := Primrec.fst (α := ℕ × ℕ × Cond) (β := ℕ)
  have ha : Ar A (fun z : (ℕ × ℕ × Cond) × ℕ => z.2 ∈ A) := Ar.ask.sub Primrec.snd
  have hb := Primrec.fst (α := (ℕ × ℕ × Cond) × ℕ) (β := Cond)
  have hk := Primrec.fst.comp (hz.comp hb)
  have he := Primrec.fst.comp (Primrec.snd.comp (hz.comp hb))
  have hp := Primrec.snd.comp (Primrec.snd.comp (hz.comp hb))
  have hl := (arLow (X := A)).sub (hk.pair Primrec.snd)
  have hd := (arTests (X := ∅)).sub (he.pair ((Primrec.snd.comp hb).pair Primrec.snd))
  exact (ha.neg.both (hl.both (hd.both (arSubset.sub (Primrec.snd.pair hp)))).proj).disj
    (ha.both (hl.both (hd.both (arGood.sub
      (Primrec.list_append.comp hp Primrec.snd)))).proj.neg)

theorem arDone : Ar A (fun z : ℕ × Cond => Done z.1 z.2) := by
  unfold Done
  apply Ar.both arReady
  apply Ar.all
  apply Ar.imp (arLe Primrec.snd (Primrec.fst.comp Primrec.fst))
  apply Ar.all
  apply Ar.imp (arLe Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
  exact arDefeat.sub ((Primrec.snd.comp Primrec.fst).pair
    (Primrec.snd.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))

theorem Can.weaken {k : ℕ} {p q : Cond} {D : Cond → Prop} (h : Can k q D)
    (hs : p ⊆ q) : Can k p D := by
  obtain ⟨r,hl,hd,hg⟩ := h
  refine ⟨r,hl,hd,good_sub hg ?_⟩
  intro x hx
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp (fun h => hs h) id)

theorem Defeat.extend {k e : ℕ} {p q : Cond} (h : Defeat k e p) (hs : p ⊆ q) :
    Defeat k e q := by
  obtain ⟨n,h⟩ := h
  refine ⟨n,?_⟩
  rcases h with ⟨ha,r,hl,hd,hr⟩|⟨ha,hc⟩
  · exact Or.inl ⟨ha,r,hl,hd,fun _ hx => hs (hr hx)⟩
  · exact Or.inr ⟨ha,fun h => hc (h.weaken hs)⟩

theorem Ready.add {t k : ℕ} {p q : Cond} (h : Ready t p) (hk : k ≤ t) (hl : Low k q)
    (hg : Good (p ++ q)) : Ready t (p ++ q) := by
  obtain ⟨_,hp,hs,hc⟩ := h
  have hlo : Low t (p ++ q) := by
    intro a ha
    exact (List.mem_append.mp ha).elim (hp a) (fun hh => le_trans (hl a hh) hk)
  refine ⟨hg,hlo,?_,?_⟩
  · intro a ha h0
    obtain ⟨b,hb,h1,h2⟩ := hc _ (hlo a ha) 0 (Nat.zero_le _)
    have eq := (hg b (List.mem_append_left _ hb) a ha).1 h1 (h2.trans h0.symm)
    subst b
    exact hs _ hb h0
  · intro i hi n hn
    obtain ⟨a,ha,h⟩ := hc i hi n hn
    exact ⟨a,List.mem_append_left _ ha,h⟩

theorem defeatOne {t k : ℕ} {p : Cond} (hp : Ready t p) (hk : k ≤ t) (e : ℕ) :
    ∃ q : Cond, p ⊆ q ∧ Ready t q ∧ Defeat k e q := by
  by_cases h : ∃ n, n ∉ A ∧ Can k p (candidate e n)
  · obtain ⟨n,hn,q,hl,hd,hg⟩ := h
    exact ⟨p ++ q,fun _ hx => List.mem_append_left _ hx,hp.add hk hl hg,
      n, Or.inl ⟨hn,q,hl,hd,fun _ hx => List.mem_append_right _ hx⟩⟩
  · have hex : ∃ n, n ∈ A ∧ ¬ Can k p (candidate e n) := by
      by_contra hf
      exact strictBase ((arCanFixed k e p).congr fun n =>
        ⟨fun hc => of_not_not fun hn => h ⟨n,hn,hc⟩,
         fun hn => of_not_not fun hc => hf ⟨n,hn,hc⟩⟩)
    obtain ⟨n,hn,hc⟩ := hex
    exact ⟨p,fun _ h => h,hp,n,Or.inr ⟨hn,hc⟩⟩

theorem finish {t : ℕ} {p : Cond} (hp : Valid t p) :
    ∃ q : Cond, p ⊆ q ∧ Done t q := by
  have aux (l : List (ℕ × ℕ)) : ∃ q : Cond, p ⊆ q ∧ Ready t q ∧
      ∀ x ∈ l, x.1 ≤ t → Defeat x.1 x.2 q := by
    induction l with
    | nil =>
      obtain ⟨q,hq,hr⟩ := fillAll hp
      exact ⟨q,hq,hr,by simp⟩
    | cons x l ih =>
      obtain ⟨q,hs,hq,hc⟩ := ih
      by_cases hx : x.1 ≤ t
      · obtain ⟨r,hr,hv,ha⟩ := defeatOne hq hx x.2
        refine ⟨r,fun _ h => hr (hs h),hv,?_⟩
        intro y hy hle
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ha
        · exact (hc y hy hle).extend hr
      · refine ⟨q,hs,hq,fun y hy hle => hc y ?_ hle⟩
        rcases List.mem_cons.mp hy with rfl|hy
        · contradiction
        · exact hy
  obtain ⟨q,hq,hr,hc⟩ := aux ((List.range (t+1)).product (List.range (t+1)))
  exact ⟨q,hq,hr,fun i hi n hn => hc (i,n) (by simp; omega) hi⟩

theorem Good.compatible_append {p q : Cond} (hp : Good p) (hq : Good q)
    (h : ∀ a ∈ p, ∀ b ∈ q, Compatible a b ∧ Compatible b a) : Good (p ++ q) := by
  intro x hx y hy
  rcases List.mem_append.mp hx with hx|hx <;> rcases List.mem_append.mp hy with hy|hy
  · exact hp x hx y hy
  · exact (h x hx y hy).1
  · exact (h y hy x hx).2
  · exact hq x hx y hy

/-- Cells strictly more than one level above a test cannot obstruct it. -/
theorem restrictDefeat {k e : ℕ} {p : Cond} (hg : Good p) (hd : Defeat k e p) :
    ∃ q : Cond, q ⊆ p ∧ Low (k+1) q ∧ Defeat k e q := by
  let q := p.filter fun a => decide (lev a ≤ k+1)
  have mem (a : Cell) : a ∈ q ↔ a ∈ p ∧ lev a ≤ k+1 := by simp [q]
  refine ⟨q,fun a ha => ((mem a).1 ha).1,fun a ha => ((mem a).1 ha).2,?_⟩
  obtain ⟨n,hn⟩ := hd
  refine ⟨n,?_⟩
  rcases hn with ⟨ha,r,hl,hr,hs⟩|⟨ha,hc⟩
  · refine Or.inl ⟨ha,r,hl,hr,fun a hx => (mem a).2 ⟨hs hx,?_⟩⟩
    exact Nat.le_succ_of_le (hl a hx)
  · refine Or.inr ⟨ha,?_⟩
    rintro ⟨r,hl,hr,hgr⟩
    have hrg : Good r := good_sub hgr (fun _ h => List.mem_append_right _ h)
    refine hc ⟨r,hl,hr,hg.compatible_append hrg ?_⟩
    intro a ha b hb
    by_cases h : lev a ≤ k+1
    · have h1 : a ∈ q ++ r := List.mem_append_left _ ((mem a).2 ⟨ha,h⟩)
      have h2 : b ∈ q ++ r := List.mem_append_right _ hb
      exact ⟨hgr _ h1 _ h2,hgr _ h2 _ h1⟩
    · have h1 := hl b hb
      unfold Compatible Forces
      constructor <;> constructor <;> intros <;> omega

end Requirements

section Run
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/- At stage t, keep exactly the earlier commitments which still look
correct at their own level. This is an arithmetic test in A, independent
of which stages will turn out to be true. -/
abbrev Run := ℕ → Cond

def Kept (S : Run) (t : ℕ) (a : Cell) : Prop :=
  ∃ s, s < t ∧ a ∈ S s ∧ prior (lev a) s t

def Legal (S : Run) (t : ℕ) (p : Cond) : Prop :=
  Done t p ∧ ∀ a, Kept S t a → a ∈ p

def Regular (S : Run) := ∀ t, Legal S t (S t)

theorem together {S : Run} {t : ℕ} (h : ∀ s < t, Legal S s (S s))
    {a b : Cell} (ha : Kept S t a) (hb : Kept S t b)
    (hle : lev b ≤ lev a) (hne : lev a ≤ lev b + 1) :
    ∃ u < t, a ∈ S u ∧ b ∈ S u := by
  obtain ⟨s,hs,ha,hsa⟩ := ha
  obtain ⟨u,hu,hb,hub⟩ := hb
  rcases lt_trichotomy s u with hlt|rfl|hgt
  · have hsu := prior_tree (prior_down hsa hle) hub hlt.le
    have hs' : prior (lev a) s u := by
      rcases hle.eq_or_lt with he|he
      · rwa [← he]
      · have heq : lev a = lev b + 1 := by omega
        rw [heq] at hsa ⊢
        exact prior_between hsa hsu hub
    exact ⟨u,hu,(h u hu).2 a ⟨s,hlt,ha,hs'⟩,hb⟩
  · exact ⟨s,hs,ha,hb⟩
  · have hus := prior_tree hub (prior_down hsa hle) hgt.le
    exact ⟨s,hs,ha,(h s hs).2 b ⟨u,hgt,hb,hus⟩⟩

theorem nextLegal {S : Run} {t : ℕ} (h : ∀ s < t, Legal S s (S s)) :
    ∃ p, Legal S t p := by
  let p := (List.range t).flatMap fun s =>
    (S s).filter (fun a => decide (prior (lev a) s t))
  have hm (a : Cell) : a ∈ p ↔ Kept S t a := by
    simp [p,Kept]
  have hv : Valid t p := by
    refine ⟨?_,?_,?_⟩
    · intro a ha b hb
      by_cases hn : lev b ≤ lev a ∧ lev a ≤ lev b + 1
      · obtain ⟨u,hu,h1,h2⟩ := together h ((hm a).1 ha) ((hm b).1 hb) hn.1 hn.2
        exact (h u hu).1.1.1 a h1 b h2
      · unfold Compatible Forces
        constructor <;> intros <;> omega
    · intro a ha
      obtain ⟨s,hs,ha,_⟩ := (hm a).1 ha
      exact le_trans ((h s hs).1.1.2.1 a ha) hs.le
    · intro a ha h0
      obtain ⟨s,hs,ha,hp⟩ := (hm a).1 ha
      exact ((h s hs).1.1.2.2.1 a ha h0).trans (key_eq hp)
  obtain ⟨q,hq,hd⟩ := finish hv
  exact ⟨q,hd,fun a ha => hq ((hm a).2 ha)⟩

abbrev History := ℕ × List Cond

def readHist (l : List Cond) : Run := fun s => l.getD s []

def Permitted (z : History) (p : Cond) := Legal (readHist z.2) z.1 p

theorem arPermitted : Ar A (fun z : History × Cond => Permitted z.1 z.2) := by
  unfold Permitted Legal
  apply Ar.both (arDone.sub ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  apply Ar.all
  refine Ar.imp ?_ (arMem Primrec.snd (Primrec.snd.comp Primrec.fst))
  unfold Kept readHist
  apply Ar.ex
  have hz := Primrec.fst (α := (History × Cond) × Cell) (β := ℕ)
  have hh := Primrec.fst.comp (Primrec.fst.comp hz)
  have ht := Primrec.fst.comp hh
  have hl := Primrec.snd.comp hh
  have ha := Primrec.snd.comp hz
  exact (arLt Primrec.snd ht).both
    ((arMem ha ((Primrec.list_getD []).comp hl Primrec.snd)).both
      (arPrior.sub ((levPR.comp ha).pair (Primrec.snd.pair ht))))

theorem getAction :
    ∃ F : History → Cond, Fn A F ∧
      ∀ z, (∃ p, Permitted z p) → Permitted z (F z) := by
  apply selectFn (P := fun z q => (∃ p, Permitted z p) → Permitted z q)
  · exact (arPermitted.proj.sub Primrec.fst).imp arPermitted
  · intro z
    by_cases h : ∃ p, Permitted z p
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ => hp⟩
    · exact ⟨[],fun hh => (h hh).elim⟩

def hist (F : History → Cond) : ℕ → List Cond
  | 0 => []
  | t+1 => hist F t ++ [F (t,hist F t)]

def play (F : History → Cond) (t : ℕ) := F (t,hist F t)

theorem playFn {F : History → Cond} (hf : Fn A F) : Fn A (play F) := by
  have hh : Fn A (fun z : ℕ × ℕ => hist F z.2) := by
    apply fnRec (u := fun _ => hist F) (F := fun _ i l => l ++ [F (i,l)])
      (fn (Primrec.const [])) _ (fun _ _ => rfl)
    have ht := Primrec.snd (α := ℕ) (β := ℕ × List Cond)
    have hl := Primrec.snd.comp ht
    have hs := hf.sub ht
    have h1 := (hs.pair (fn (Primrec.const ([] : List Cond)))).map Primrec.list_cons
    exact ((fn hl).pair h1).map Primrec.list_append
  exact hf.comp ((fn Primrec.id).pair (hh.sub (Primrec.id.pair Primrec.id)))

theorem hist_eq (F : History → Cond) (t : ℕ) : hist F t = tab t (play F) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hist]
    change hist F t ++ [play F t] = _
    rw [ih]
    simp [tab,List.range_succ]

theorem regularPlay {F : History → Cond}
    (hF : ∀ z, (∃ p, Permitted z p) → Permitted z (F z)) : Regular (play F) := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have he (p : Cond) : Permitted (t,hist F t) p ↔ Legal (play F) t p := by
      unfold Permitted Legal Kept readHist
      simp only [hist_eq]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro a
      apply imp_congr_left
      apply exists_congr
      intro s
      apply and_congr_right
      intro hs
      rw [tab_get hs]
    obtain ⟨p,hp⟩ := nextLegal ih
    exact (he _).1 (hF _ ⟨p,(he p).2 hp⟩)

theorem regularRun : ∃ S : Run, Regular S ∧ Fn A S := by
  obtain ⟨F,hf,hF⟩ := getAction
  exact ⟨play F,regularPlay hF,playFn hf⟩

end Run

section World
variable {X Y : Set ℕ} {α β γ δ : Type} [Primcodable α] [Primcodable β]
  [Primcodable γ] [Primcodable δ]

/-- The limiting diagram retains cells from true stages at their own
level. At level zero every stage is true. -/
def World (S : Run) (a : Cell) := ∃ t, TrueAt (lev a) t ∧ a ∈ S t

def layer (S : Run) (i n : ℕ) := ∃ a, World S a ∧ lev a = i ∧ pos a = n ∧ val a = true

def Xset (S : Run) : Set ℕ := {n | layer S 0 n}

def Coherent (W : Cell → Prop) := ∀ a, W a → ∀ b, W b → Compatible a b
def Meets (W : Cell → Prop) := ∀ k e, ∃ p, Holds W p ∧ Defeat k e p

variable {S : Run}

theorem Regular.later (h : Regular S) {a : Cell} {t u : ℕ}
    (ht : TrueAt (lev a) t) (ha : a ∈ S t) (hu : TrueAt (lev a) u) (hlt : t < u) :
    a ∈ S u := (h u).2 a ⟨t,hlt,ha,ht.chain hu hlt.le⟩

theorem Regular.coherent (h : Regular S) : Coherent (World S) := by
  rintro a ⟨s,hs,ha⟩ b ⟨t,ht,hb⟩
  obtain ⟨u,hu,hle,_⟩ := ample (max (lev a) (lev b)) (max s t + 1)
  exact (h u).1.1.1 a (h.later hs ha (hu.down (le_max_left _ _)) (by omega))
    b (h.later ht hb (hu.down (le_max_right _ _)) (by omega))

theorem Regular.meets (h : Regular S) : Meets (World S) := by
  intro k e
  obtain ⟨t,ht,hle,_⟩ := ample (k+1) (max k e)
  obtain ⟨q,hs,hl,hd⟩ := restrictDefeat (h t).1.1.1
    ((h t).1.2 k (by omega) e (by omega))
  exact ⟨q,fun a ha => ⟨t,ht.down (hl a ha),hs ha⟩,hd⟩

theorem Regular.cell (h : Regular S) (i n : ℕ) :
    ∃ a, World S a ∧ lev a = i ∧ pos a = n := by
  obtain ⟨t,ht,hle,_⟩ := ample i (max i n)
  obtain ⟨a,ha,h1,h2⟩ := (h t).1.1.2.2.2 i (by omega) n (by omega)
  exact ⟨a,⟨t,h1.symm ▸ ht,ha⟩,h1,h2⟩

theorem Regular.read (h : Regular S) {a : Cell} (ha : World S a) :
    layer S (lev a) (pos a) ↔ val a = true := by
  constructor
  · rintro ⟨b,hb,h1,h2,hv⟩
    rwa [(h.coherent b hb a ha).1 h1 h2] at hv
  · exact fun hv => ⟨a,ha,rfl,rfl,hv⟩

theorem Regular.root (h : Regular S) (i : ℕ) : layer S i 0 ↔ i ∈ omegaJump A := by
  obtain ⟨a,ha,hl,hp⟩ := h.cell i 0
  have hr := h.read ha
  obtain ⟨t,ht,hb⟩ := ha
  rw [← hl,← hp]
  exact hr.trans (((h t).1.1.2.2.1 a hb hp).trans (key_true ht))

theorem Regular.limits (h : Regular S) (i : ℕ) :
    layer S (i+1) = tailOn (layer S i) := by
  funext n
  apply propext
  obtain ⟨a,ha,hl,hp⟩ := h.cell (i+1) n
  have hu : layer S (i+1) n ↔ val a = true := by simpa [hl,hp] using h.read ha
  have hv (j : ℕ) (hj : bar a ≤ j) : layer S i (slot n j) ↔ val a = true := by
    obtain ⟨b,hb,h1,h2⟩ := h.cell i (slot n j)
    have he : Forces a (lev b) (pos b) := ⟨by rw [hl,h1],j,by rw [h2,hp],hj⟩
    rw [(h.coherent a ha b hb).2 he]
    simpa [h1,h2] using h.read hb
  constructor
  · exact fun x => ⟨bar a, fun j hj => (hv j hj).2 (hu.1 x)⟩
  · rintro ⟨m,hm⟩
    exact hu.2 ((hv (max (bar a) m) (le_max_left _ _)).1 (hm _ (le_max_right _ _)))

theorem arBottom (hf : Fn A S) : Ar A (fun n => n ∈ Xset S) := by
  have h : Ar A (fun n => ∃ a : Cell, ∃ t : ℕ, a ∈ S t ∧
      lev a = 0 ∧ pos a = n ∧ val a = true) := by
    apply Ar.ex
    apply Ar.ex
    have ha := Primrec.snd.comp (Primrec.fst (α := ℕ × Cell) (β := ℕ))
    have hm : Ar A (fun z : (ℕ × Cell) × ℕ => z.1.2 ∈ S z.2) :=
      (arMem Primrec.fst Primrec.snd).app ((fn ha).pair (hf.sub Primrec.snd))
    exact hm.both ((arEq (levPR.comp ha) (Primrec.const 0)).both
      ((arEq (posPR.comp ha) (Primrec.fst.comp Primrec.fst)).both
        (arEq (valPR.comp ha) (Primrec.const true))))
  apply h.congr
  intro n
  constructor
  · rintro ⟨a,t,ha,hl,hp,hv⟩
    exact ⟨a,⟨t,by rw [hl]; exact True.intro,ha⟩,hl,hp,hv⟩
  · rintro ⟨a,⟨t,_,ha⟩,hl,hp,hv⟩
    exact ⟨a,t,ha,hl,hp,hv⟩

theorem Regular.high (h : Regular S) : Ar (omegaJump (Xset S)) (fun n => n ∈ omegaJump A) := by
  have ha := arLimits (U := layer S) (X := Xset S) Ar.ask h.limits
  exact (ha.sub (Primrec.id.pair (Primrec.const 0))).congr h.root

end World

section Finish
variable {α β : Type} [Primcodable α] [Primcodable β]
variable {W : Cell → Prop} {S : Run}

/- A positive observation needs only finitely many cells in a bounded
number of layers. The bound is uniform over all inputs to the test. -/
def Seen (W : Cell → Prop) (k : ℕ) (D : Cond → Prop) :=
  ∃ q, Low k q ∧ D q ∧ Holds W q

def ReadBy (W : Cell → Prop) (P : α → Prop) :=
  ∃ (k : ℕ) (D : α × Cond → Prop), Ar ∅ D ∧
    ∀ x, P x ↔ Seen W k (fun q => D (x,q))

theorem Coherent.can (h : Coherent W) {p : Cond} (hp : Holds W p)
    {k : ℕ} {D : Cond → Prop} (hs : Seen W k D) : Can k p D := by
  obtain ⟨q,hl,hd,hq⟩ := hs
  have hu : Holds W (p ++ q) := fun a ha =>
    (List.mem_append.mp ha).elim (hp a) (hq a)
  exact ⟨q,hl,hd,fun a ha b hb => h a (hu a ha) b (hu b hb)⟩

theorem Holds.seen {p : Cond} (h : Holds W p) {k : ℕ} {D : Cond → Prop}
    (hh : Has k p D) : Seen W k D := by
  obtain ⟨q,hl,hd,hq⟩ := hh
  exact ⟨q,hl,hd,fun a ha => h a (hq ha)⟩

/- A test ignoring the numerical input still has to disagree with A.
Thus if no witness occurs, some finite condition obstructs every witness.
Only one extra layer can contribute to such an obstruction. -/
theorem Meets.obstruction (h : Meets W) (hc : Coherent W) (k : ℕ)
    {D : Cond → Prop} (hd : Ar ∅ D) :
    ¬ Seen W k D ↔ Seen W (k+1) (fun p => ¬ Can k p D) := by
  constructor
  · intro hn
    obtain ⟨e,he⟩ := (hd.sub (Primrec.snd (α := ℕ))).index
    have eq (n : ℕ) : candidate e n = D :=
      funext fun q => propext (he (n,q)).symm
    obtain ⟨p,hp,hf⟩ := h k e
    obtain ⟨q,hq,hl,n,hh⟩ := restrictDefeat
      (fun a ha b hb => hc a (hp a ha) b (hp b hb)) hf
    have hw : Holds W q := fun a ha => hp a (hq ha)
    rw [eq n] at hh
    rcases hh with ⟨_,hy⟩|⟨_,hy⟩
    · exact (hn (hw.seen hy)).elim
    · exact ⟨q,hl,hy,hw⟩
  · rintro ⟨p,_,hn,hp⟩ hs
    exact hn (hc.can hp hs)

theorem arBlocked {D : α × Cond → Prop} (hd : Ar ∅ D) (k : ℕ) :
    Ar ∅ (fun z : α × Cond => ¬ Can k z.2 (fun q => D (z.1,q))) := by
  apply Ar.neg
  unfold Can
  apply Ar.ex
  exact (arLow.sub ((Primrec.const k).pair Primrec.snd)).both
    ((hd.sub ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).both
      (arGood.sub (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)))

theorem arHas {D : α × Cond → Prop} (hd : Ar ∅ D) (k : ℕ) :
    Ar ∅ (fun z : α × Cond => Has k z.2 (fun q => D (z.1,q))) := by
  unfold Has
  apply Ar.ex
  exact (arLow.sub ((Primrec.const k).pair Primrec.snd)).both
    ((hd.sub ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).both
      (arSubset.sub (Primrec.snd.pair (Primrec.snd.comp Primrec.fst))))

theorem ReadBy.and {P Q : α → Prop} (hp : ReadBy W P) (hq : ReadBy W Q) :
    ReadBy W (fun x => P x ∧ Q x) := by
  obtain ⟨k,D,hd,hdx⟩ := hp
  obtain ⟨l,E,he,hex⟩ := hq
  refine ⟨max k l,_,(arHas hd k).both (arHas he l),fun x => ?_⟩
  change P x ∧ Q x ↔ _
  rw [hdx,hex]
  constructor
  · rintro ⟨⟨p,hl,hp,hw⟩,q,hl',hq,hw'⟩
    refine ⟨p ++ q,?_,⟨⟨p,hl,hp,fun _ ha => List.mem_append_left _ ha⟩,
      ⟨q,hl',hq,fun _ ha => List.mem_append_right _ ha⟩⟩,?_⟩
    · intro a ha
      exact (List.mem_append.mp ha).elim (fun h => le_max_of_le_left (hl a h))
        (fun h => le_max_of_le_right (hl' a h))
    · exact fun a ha => (List.mem_append.mp ha).elim (hw a) (hw' a)
  · rintro ⟨p,_,⟨h1,h2⟩,hw⟩
    exact ⟨hw.seen h1,hw.seen h2⟩

theorem ReadBy.existsOf {P : α × β → Prop} (hp : ReadBy W P) :
    ReadBy W (fun x => ∃ y, P (x,y)) := by
  obtain ⟨k,D,hd,he⟩ := hp
  have ha : Ar ∅ (fun z : α × Cond => ∃ y, D ((z.1,y),z.2)) := by
    apply Ar.ex
    exact hd.sub (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst))
  refine ⟨k,_,ha,fun x => ?_⟩
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨q,hl,hd,hw⟩ := (he (x,y)).1 hy
    exact ⟨q,hl,⟨y,hd⟩,hw⟩
  · rintro ⟨q,hl,⟨y,hd⟩,hw⟩
    exact ⟨y,(he (x,y)).2 ⟨q,hl,hd,hw⟩⟩

theorem readBottom : ReadBy (World S) (fun n => n ∈ Xset S) := by
  have ha : Ar ∅ (fun z : ℕ × Cond => ∃ a ∈ z.2,
      lev a = 0 ∧ pos a = z.1 ∧ val a = true) := by
    apply Ar.ex
    exact (arMem Primrec.snd (Primrec.snd.comp Primrec.fst)).both
      ((arEq (levPR.comp Primrec.snd) (Primrec.const 0)).both
        ((arEq (posPR.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).both
          (arEq (valPR.comp Primrec.snd) (Primrec.const true))))
  refine ⟨0,_,ha,fun n => ?_⟩
  constructor
  · rintro ⟨a,hw,hl,hp,hv⟩
    refine ⟨[a],?_,⟨a,List.mem_cons_self,hl,hp,hv⟩,?_⟩
    · intro b hb
      rw [List.mem_singleton.mp hb,hl]
    · intro b hb
      rwa [List.mem_singleton.mp hb]
  · rintro ⟨q,_,⟨a,ha,hb⟩,hw⟩
    exact ⟨a,hw a ha,hb⟩

theorem Regular.readAr (h : Regular S) {P : α → Prop} (hp : Ar (Xset S) P) :
    ReadBy (World S) P := by
  induction hp with
  | @base α _ P hp =>
    refine ⟨0,_,(Ar.base (X := ∅) hp).sub Primrec.fst,fun x => ?_⟩
    exact ⟨fun hx => ⟨[],by simp [Low],hx,by simp [Holds]⟩,fun ⟨_,_,hx,_⟩ => hx⟩
  | ask => exact readBottom
  | sub _ hf ih =>
    obtain ⟨k,D,hd,he⟩ := ih
    exact ⟨k,_,hd.sub ((hf.comp Primrec.fst).pair Primrec.snd),fun x => he _⟩
  | neg _ ih =>
    obtain ⟨k,D,hd,he⟩ := ih
    refine ⟨k+1,_,arBlocked hd k,fun x => ?_⟩
    exact (not_congr (he x)).trans (h.meets.obstruction h.coherent k
      (hd.sub ((Primrec.const x).pair Primrec.id)))
  | both _ _ ih ij => exact ih.and ij
  | proj _ ih => exact ih.existsOf

theorem Regular.incomplete (h : Regular S) : ¬ ArithLe A (Xset S) := by
  intro ha
  obtain ⟨k,D,hd,he⟩ := h.readAr (arith_iff.mp ha)
  obtain ⟨e,hi⟩ := hd.index
  obtain ⟨p,hp,n,hn⟩ := h.meets k e
  have eq : candidate e n = fun q => D (n,q) :=
    funext fun q => propext (hi (n,q)).symm
  rw [eq] at hn
  rcases hn with ⟨hno,hy⟩|⟨hy,hno⟩
  · exact hno ((he n).2 (hp.seen hy))
  · exact hno (h.coherent.can hp ((he n).1 hy))

end Finish

end Direct481051
end

open Direct481051

theorem OMA.solution : type_of% @OMA.S_mo_481051.main := by
  obtain ⟨S,hs,hf⟩ := regularRun
  have hx := arBottom hf
  exact ⟨Xset S,⟨arith_iff.mpr hx,hs.incomplete⟩,
    arith_iff.mpr (jumpMonoAr hx),arith_iff.mpr hs.high⟩

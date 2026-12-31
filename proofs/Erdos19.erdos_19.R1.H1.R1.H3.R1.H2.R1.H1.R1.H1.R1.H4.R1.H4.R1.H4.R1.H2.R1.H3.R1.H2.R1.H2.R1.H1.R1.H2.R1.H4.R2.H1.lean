import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2
import Mathlib

namespace StarSearch
open Finset

/- ### Evaluation helpers -/

def force {β : Type} (a : Nat) (k : Nat → β) : β := k a

/-- Force the value; in the copy for the kernel without a tag. -/
def fs {β : Type} (a : Nat) (k : Nat → β) : β := k a

def pick {β : Type} (c : Bool) (a b : β) : β := Bool.rec b a c

theorem pick_eq {β : Type} (c : Bool) (a b : β) : pick c a b = if c then a else b := by
  cases c <;> rfl

theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

def one (c : Nat) : Nat := Nat.shiftLeft 1 c

theorem one_bit (c j : Nat) : (one c).testBit j = decide (c = j) := by
  change (1 <<< c).testBit j = _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

def bit (m i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

theorem bit_testBit (m i : Nat) : bit m i = m.testBit i := by
  have h1 : (m >>> i) &&& 1 = (m.testBit i).toNat := by
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  change Nat.beq ((m >>> i) &&& 1) 1 = _
  rw [h1]
  cases m.testBit i <;> rfl

theorem log2_bit (q : Nat) (h : q ≠ 0) : q.testBit (Nat.log2 q) = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 := Nat.log2_self_le h
  have h2 := Nat.lt_log2_self (n := q)
  have : q / 2^(Nat.log2 q) = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [pow_succ] at h2; omega
  rw [this]; rfl

/-- Find a one in a number by means of a table; the kernel computes logarithms slowly. -/
def look (T p s M q : Nat) : Nat :=
  fs (Nat.land (Nat.shiftRight T (Nat.mul s (Nat.mod (Nat.xor q (Nat.land q (Nat.pred q))) p))) M)
    fun i => pick (bit q i) i (Nat.log2 q)

theorem look_bit (T p s M q : Nat) (h : q ≠ 0) : q.testBit (look T p s M q) = true := by
  rw [look, fs, pick_eq]
  split_ifs with h0
  · rwa [bit_testBit] at h0
  · exact log2_bit q h

/-- A one in the number of a set of blocks. -/
def lgB (q : Nat) : Nat :=
  look 567079554249379957310324389020172673709139339531168555518487517823286340960701441190367587287516451138845104030617268744018109308568404608388765548123031624607918435241276313045537971717147690029802611804652271563125911366942353412657153677899469842044951553021781383623753728 131 7 127 q

/-- A one in the number of a set of lanes. -/
def lgC (q : Nat) : Nat :=
  look 98574912723333443037764400562512715829872869587432006430890033639689250689774254096344170298645178357682131277213406913739559499457319865125200757998180314339459998521258586141342360739454951829591606012704422426543736924897182738586225581818406392327317200749038619109576261753908594644486663097446221908209847774443462351718905529493577510454399780710081013476389069921729574058938465084673175380185913917601268019440774002527920057141167207110498402197240170776594066896690073661571642392051911789078025221528340726686873912533080570472600022452214962139787676911248813848740120678463061556718108657811795853732411360233707969110618129278664263954062206061224264311157134379647725418152865189130616456925221464968581250620193294378213736297028585165973712884845041226543205672428461971363154192343282869625275443220685803335634081480217871944305238953046691121706738432933783177837243098028293019536265758627954435996489600345484384002454414786552488892745388392819972864519519269050711987153721135961352488231450570633889712615556464920786307567338905922714220210659841467237559689958883284605716584624516093299938743467094603197037793434811271129896428898337698261042852590056575785983197221242136985135032869645079810902585677147629717550272348075695791356237932055000323910972090684370046798463354582018860587153686275496532205955996274698647406969501024353291858196156870889418805895542665559166029558366071853572554856933294370067805082309589793634808393360696298679152911225749626568278851996048988688241409896054644595544005387087723921238572393439700275850749491073832784462403379531801404266980102102261339106836480 541 10 1023 q

theorem lgB_bit (q : Nat) (h : q ≠ 0) : q.testBit (lgB q) = true := look_bit _ _ _ _ q h

theorem lgC_bit (q : Nat) (h : q ≠ 0) : q.testBit (lgC q) = true := look_bit _ _ _ _ q h

/-- Remove a one. -/
def drop (q c : Nat) : Nat := Nat.xor q (one c)

theorem drop_bit (q c : Nat) (h : q.testBit c = true) (j : Nat) :
    (drop q c).testBit j = (q.testBit j && !decide (c = j)) := by
  change (q ^^^ one _).testBit j = _
  rw [Nat.testBit_xor, one_bit]
  by_cases hj : c = j
  · subst hj; simp [h]
  · simp [hj]

/-- The number has at most `n` ones, all of them below `W`. -/
def Few (W n q : Nat) : Prop := ∃ s : Finset ℕ, #s ≤ n ∧ ∀ i, q.testBit i = true → i < W ∧ i ∈ s

theorem Few.zero {W q : Nat} (h : Few W 0 q) : q = 0 := by
  obtain ⟨s, h1, h2⟩ := h
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.zero_testBit, Bool.eq_false_iff]
  intro hi
  have := (h2 i hi).2
  rw [card_eq_zero.mp (Nat.le_zero.mp h1)] at this
  exact absurd this (notMem_empty i)

theorem Few.lt {W n q i : Nat} (h : Few W n q) (hi : q.testBit i = true) : i < W := by
  obtain ⟨s, -, h2⟩ := h; exact (h2 i hi).1

theorem Few.drop {W n q c : Nat} (h : Few W (n+1) q) (hc : q.testBit c = true) :
    Few W n (drop q c) := by
  obtain ⟨s, h1, h2⟩ := h
  refine ⟨s.erase c, ?_, fun i hi => ?_⟩
  · rw [card_erase_of_mem (h2 c hc).2]; omega
  · rw [drop_bit q c hc, Bool.and_eq_true] at hi
    obtain ⟨k1, k2⟩ := h2 i hi.1
    refine ⟨k1, mem_erase.mpr ⟨?_, k2⟩⟩
    rintro rfl
    simp at hi

theorem few_of_lt {W q : Nat} (h : q < 2^W) : Few W W q := by
  refine ⟨range W, by rw [card_range], fun i hi => ?_⟩
  have : i < W := by
    by_contra hn
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))]
      at hi
    cases hi
  exact ⟨this, mem_range.mpr this⟩

/- ### Families of blocks -/

abbrev Block := Finset (Fin 13)

/-- The block with a given mask. -/
def D (m : Nat) : Block := univ.filter fun i : Fin 13 => m.testBit i = true

theorem mem_D (m : Nat) (i : Fin 13) : i ∈ D m ↔ m.testBit i = true := by simp [D]

def Col (F : Finset Block) : Prop := ∃ (T : Finset ℕ) (c : Block → ℕ), #T ≤ 6 ∧
  (∀ a ∈ F, c a ∈ T) ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def Cl (F : Finset Block) : Prop := ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty

def Lab (F : Finset Block) : Prop := ∃ (q : Equiv.Perm (Fin 13)) (c : Block → Fin 13),
  (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
  ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

def Deg (F : Finset Block) : Prop := ∃ v : Fin 13, 6 ≤ #(F.filter fun b => v ∈ b)

def Fine (F : Finset Block) : Prop := Col F ∨ Lab F ∨ Deg F ∨ Cl F

theorem fine_mono {F G : Finset Block} (h : F ⊆ G) (hF : Deg F ∨ Cl F) : Fine G := by
  rcases hF with ⟨v, hv⟩ | ⟨K, hK, h1, h2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨v, le_trans hv (card_le_card (filter_subset_filter _ h))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨K, hK.trans h, h1, h2⟩))

/- ### The checker for the last four blocks -/

structure Blk where
  i : Nat
  K : Nat

structure Kid where
  i : Nat
  K : Nat
  np : Nat

/-- All ways to place the block `i` in the colorings of a list. -/
def ext (LM i K : Nat) (cs : List Nat) : List Nat :=
  List.rec [] (fun X _ ih => fs (Nat.land (Nat.shiftRight X i) LM) fun v =>
    Nat.rec (fun _ => ih) (fun _ go v => pick (Nat.beq v 0) ih (fs (lgC v) fun c =>
      force (Nat.xor X (Nat.land X (Nat.shiftLeft K c))) fun X' =>
      fs (drop v c) fun v' => X' :: go v')) 6 v) cs

def lz {β : Type} (a : Nat) (k : Nat → β) : β := k a

/-- The number of lanes in which a block is free, as three binary digits. -/
def tally {β : Type} (W X : Nat) (k : Nat → Nat → Nat → β) : β :=
  lz (Nat.shiftRight X W) fun a => lz (Nat.shiftRight X (Nat.mul 2 W)) fun b =>
  lz (Nat.xor X a) fun u => lz (Nat.xor u b) fun s =>
  lz (Nat.lor (Nat.land X a) (Nat.land b u)) fun m =>
  lz (Nat.shiftRight s (Nat.mul 3 W)) fun s' => lz (Nat.shiftRight m (Nat.mul 3 W)) fun m' =>
  lz (Nat.land s s') fun c => lz (Nat.xor m m') fun w =>
  lz (Nat.xor s s') fun b0 => lz (Nat.xor w c) fun b1 =>
  lz (Nat.lor (Nat.land m m') (Nat.land c w)) fun b2 => k b0 b1 b2

def shifts (W : Nat) : List Nat :=
  [Nat.mul 5 W, Nat.mul 4 W, Nat.mul 3 W, Nat.mul 2 W, W, 0]

def atl (k : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih x => pick (Nat.beq x 0) false
    (fs (drop x (lgB x)) ih)) k

/-- `row` gives for a block the blocks which it meets (low digits) and the blocks which may
occur together with it (high digits). -/
def kidsA (W FULL tag : Nat) (row : Nat → Nat) (n : Nat) : Nat → Nat → List Kid → List Kid :=
  Nat.rec (fun _ _ t => t) (fun _ go q rem t => pick (Nat.beq q 0) t
    (fs (lgB q) fun i => lz (row i) fun e => force (drop rem i) fun rem' =>
      ⟨i, Nat.land e FULL, Nat.lor tag (Nat.land rem' (Nat.shiftRight e W))⟩ ::
        go (drop q i) rem' t)) n

def kidsW (FULL tag : Nat) (row tr : Nat → Nat) (k n : Nat) : Nat → List Kid → List Kid :=
  Nat.rec (fun _ t => t) (fun _ go q t => pick (Nat.beq q 0) t
    (fs (lgB q) fun i => lz (row i) fun e => fs (drop q i) fun q' =>
      lz (Nat.land q' (tr e)) fun np =>
      pick (atl k np) (⟨i, Nat.land e FULL, Nat.lor tag np⟩ :: go q' t) (go q' t))) n

def split (X : Nat) (lf : Nat → List Kid → List Kid) (Ls : List Nat) :
    Nat → Nat → List Kid → List Kid :=
  List.rec (fun need q t => pick (Nat.beq need 0) (lf q t) t) (fun l _ ih need q t =>
    pick (Nat.beq q 0) t (pick (Nat.beq need 0) (lf q t)
      (force (Nat.land q (Nat.shiftRight X l)) fun a =>
        ih (Nat.sub need 1) a (ih need (Nat.xor q a) t)))) Ls

def everyK (f : Nat → Nat → Nat → Bool) (L : List Kid) : Bool :=
  List.rec true (fun e _ ih => pick (force e.i fun i => force e.K fun K => force e.np fun np =>
    f i K np) ih false) L

/-- One step of the search. The list `cs` holds colorings of the blocks which are placed. -/
def body (W FULL LM : Nat) (row : Nat → Nat) (en mo : Nat → Nat → Nat → Nat) (k : Nat)
    (sub : List Blk → Nat → List Nat → Bool) (big : List Nat → Bool) (Q : List Blk) (pool : Nat)
    (cs : List Nat) : Bool :=
  List.rec (big (Q.map Blk.i)) (fun X _ _ => tally W X fun b0 b1 b2 =>
    force (Nat.land pool FULL) fun pool =>
    lz (Nat.land pool (en b0 b1 b2)) fun pe => force (Nat.xor pool pe) fun lo =>
    force (Nat.xor pe (Nat.land pe (mo b0 b1 b2))) fun ex =>
    pick (Nat.beq (Nat.lor lo ex) 0) true
      (everyK (fun i K np => sub (⟨i, K⟩ :: Q) np (ext LM i K cs))
        (kidsA W FULL 0 row W lo pool
          (split X (kidsW FULL 0 row (fun e => Nat.shiftRight e W) k W) (shifts W) k ex [])))) cs

def allBits (p : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih q => pick (Nat.beq q 0) true
    (fs (lgB q) fun j => pick (p j) (fs (drop q j) ih) false)) n

def g2 (_ b1 b2 : Nat) : Nat := Nat.lor b1 b2
def g1 (b0 b1 b2 : Nat) : Nat := Nat.lor b0 (Nat.lor b1 b2)
def g3 (b0 b1 b2 : Nat) : Nat := Nat.lor b2 (Nat.land b1 b0)
def g4 (_ _ b2 : Nat) : Nat := b2

/-- The blocks without a free lane, and those with at most one. -/
def N1 (W FULL X : Nat) : Nat := tally W X fun b0 b1 b2 => Nat.xor FULL (Nat.land (g1 b0 b1 b2) FULL)
def N2 (W FULL X : Nat) : Nat := tally W X fun b0 b1 b2 => Nat.xor FULL (Nat.land (g2 b0 b1 b2) FULL)

def laneOf (LM X i : Nat) : Nat := lgC (Nat.land (Nat.shiftRight X i) LM)

/-- The block `i` is placed; which of the blocks `np` can be the last one? -/
def last (W FULL LM i K : Nat) (fin : Nat → Bool) (cs : List Nat) : Nat → Bool :=
  List.rec (fun np => fin np) (fun X _ ih np =>
    pick (bit (N2 W FULL X) i) (pick (bit (N1 W FULL X) i) (ih np)
        (force (Nat.land np (Nat.land (N2 W FULL X) (Nat.lor (N1 W FULL X)
          (Nat.land K (Nat.shiftRight X (laneOf LM X i)))))) fun np' => pick (Nat.beq np' 0) true (ih np')))
      (force (Nat.land np (N1 W FULL X)) fun np' => pick (Nat.beq np' 0) true (ih np'))) cs

def fin2 (W FULL : Nat) (big chk : List Nat → Bool) (Q : List Blk) (i np : Nat) : Bool :=
  pick (big (i :: Q.map Blk.i)) true (pick (Nat.beq (Nat.shiftRight np W) 0)
    (allBits (fun j => chk (j :: i :: Q.map Blk.i)) W (Nat.land np FULL)) false)

/-- Pairs of blocks with the same free lane. -/
def pairs (W X LM : Nat) (row : Nat → Nat) (f : Nat → Nat → Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih q => pick (Nat.beq q 0) true
    (fs (lgB q) fun i => lz (row i) fun e => fs (drop q i) fun q' =>
      force (Nat.land (Nat.land q' e) (Nat.land (Nat.shiftRight e W)
        (Nat.shiftRight X (laneOf LM X i)))) fun np =>
      pick (Nat.beq np 0) (ih q') (pick (f i e np) (ih q') false))) n

def node2 (W FULL LM : Nat) (row : Nat → Nat) (big chk : List Nat → Bool) (Q : List Blk)
    (pool : Nat) (cs : List Nat) : Bool :=
  List.rec (big (Q.map Blk.i)) (fun X rest _ =>
    force (Nat.land (Nat.land pool FULL) (N1 W FULL X)) fun lo =>
    force (Nat.xor (Nat.land (Nat.land pool FULL) (N2 W FULL X)) lo) fun ex =>
    pick (pairs W X LM row (fun i K np => last W FULL LM i K (fin2 W FULL big chk Q i) rest np) W ex)
      (everyK (fun i K np => last W FULL LM i K (fin2 W FULL big chk Q i) rest np)
        (kidsA W FULL (one W) row W lo (Nat.land pool FULL) [])) false) cs

def node3 (W FULL LM : Nat) (row : Nat → Nat) (big chk : List Nat → Bool) :
    List Blk → Nat → List Nat → Bool :=
  body W FULL LM row g2 g3 2 (node2 W FULL LM row big chk) big

def node4 (W FULL LM : Nat) (row : Nat → Nat) (big chk : List Nat → Bool) :
    List Blk → Nat → List Nat → Bool :=
  body W FULL LM row g3 g4 3 (node3 W FULL LM row big chk) big

/- ### Soundness -/

section sound
variable (S : ℕ → Block) (st : Finset Block) (W : ℕ)

def fam (A : Finset ℕ) : Finset Block := st ∪ A.image S

theorem fam_mono {A B : Finset ℕ} (h : A ⊆ B) : fam S st A ⊆ fam S st B :=
  union_subset_union_right (image_subset_image h)

def Valid (X : ℕ) (A : Finset ℕ) : Prop := ∃ col : Block → ℕ, ∀ a ∈ fam S st A,
  col a ∈ shifts W ∧ (∀ b ∈ fam S st A, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b) ∧
  ∀ j < W, X.testBit (col a + j) = true → Disjoint a (S j)

def KOK (i K : ℕ) : Prop := i < W ∧ ∀ j < W, ¬ Disjoint (S i) (S j) → K.testBit j = true

def Claim (A : Finset ℕ) (pool r : ℕ) : Prop := ∀ R : Finset ℕ,
  (∀ j ∈ R, j < W ∧ pool.testBit j = true) → #R ≤ r →
  (∀ i ∈ R, ∀ j ∈ R, i ≠ j → #(S i ∩ S j) ≤ 1) → Fine (fam S st (A ∪ R))

variable {S st W}

theorem valid_col {X : ℕ} {A : Finset ℕ} (h : Valid S st W X A) : Col (fam S st A) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨(shifts W).toFinset, c, List.toFinset_card_le _,
    fun a ha => List.mem_toFinset.mpr (hc a ha).1, fun a ha => (hc a ha).2.1⟩

theorem place {X : ℕ} {A : Finset ℕ} (h : Valid S st W X A) (i K c : ℕ) (hK : KOK S W i K)
    (hc : c ∈ shifts W) (hb : X.testBit (c + i) = true) :
    Valid S st W (Nat.xor X (Nat.land X (Nat.shiftLeft K c))) (insert i A) := by
  classical
  obtain ⟨col, h⟩ := h
  have hX : ∀ n, (Nat.xor X (Nat.land X (Nat.shiftLeft K c))).testBit n = true →
      X.testBit n = true ∧ (K <<< c).testBit n = false := by
    intro n hn
    change (X ^^^ (X &&& (K <<< c))).testBit n = true at hn
    rw [Nat.testBit_xor, Nat.testBit_and] at hn
    revert hn
    cases X.testBit n <;> cases (K <<< c).testBit n <;> simp
  have hmem : ∀ a ∈ fam S st (insert i A), a ≠ S i → a ∈ fam S st A := by
    intro a ha hne
    rw [fam, image_insert, mem_union, mem_insert] at ha
    rw [fam, mem_union]
    tauto
  have hd : ∀ b ∈ fam S st A, col b = c → Disjoint b (S i) := by
    intro b hb' hcb
    exact (h b hb').2.2 i hK.1 (by rw [hcb]; exact hb)
  refine ⟨Function.update col (S i) c, fun a ha => ?_⟩
  by_cases hai : a = S i
  · subst hai
    rw [Function.update_self]
    refine ⟨hc, ?_, ?_⟩
    · intro b hb' hne hm
      rw [Function.update_of_ne (Ne.symm hne)]
      intro hcb
      have := hd b (hmem b hb' (Ne.symm hne)) hcb.symm
      rw [inter_comm] at hm
      exact (not_disjoint_iff_nonempty_inter.mpr hm) this
    · intro j hj hx
      by_contra hn
      have := (hX _ hx).2
      rw [Nat.testBit_shiftLeft] at this
      simp [hK.2 j hj hn] at this
  · rw [Function.update_of_ne hai]
    have ha' := hmem a ha hai
    refine ⟨(h a ha').1, ?_, fun j hj hx => (h a ha').2.2 j hj (hX _ hx).1⟩
    intro b hb' hne hm
    by_cases hbi : b = S i
    · subst hbi
      rw [Function.update_self]
      intro hcb
      exact (not_disjoint_iff_nonempty_inter.mpr hm) (hd a ha' hcb)
    · rw [Function.update_of_ne hbi]
      exact (h a ha').2.1 b (hmem b hb' hbi) hne hm

/-- A coloring extends to further blocks if they have suitable lanes. -/
theorem spread {X : ℕ} {A R : Finset ℕ} (h : Valid S st W X A) (hR : ∀ j ∈ R, j < W) (f : ℕ → ℕ)
    (h1 : ∀ j ∈ R, f j ∈ shifts W ∧ X.testBit (f j + j) = true)
    (h2 : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → f i = f j → Disjoint (S i) (S j)) :
    Col (fam S st (A ∪ R)) := by
  classical
  obtain ⟨col, h⟩ := h
  have hmem : ∀ a ∈ fam S st (A ∪ R), (¬ ∃ j ∈ R, S j = a) → a ∈ fam S st A := by
    intro a ha hn
    rw [fam, image_union, mem_union, mem_union] at ha
    rw [fam, mem_union]
    rcases ha with ha | ha | ha
    · exact Or.inl ha
    · exact Or.inr ha
    · exact absurd (mem_image.mp ha) hn
  refine ⟨(shifts W).toFinset, fun a => if h : ∃ j ∈ R, S j = a then f h.choose else col a,
    List.toFinset_card_le _, ?_, ?_⟩
  · intro a ha
    rw [List.mem_toFinset]
    dsimp only
    split_ifs with hj
    · exact (h1 _ hj.choose_spec.1).1
    · exact (h a (hmem a ha hj)).1
  · intro a ha b hb hne hm
    have hnd := not_disjoint_iff_nonempty_inter.mpr hm
    dsimp only
    split_ifs with hj hk hk
    · obtain ⟨k1, k2⟩ := hj.choose_spec
      obtain ⟨k3, k4⟩ := hk.choose_spec
      intro hf
      have := h2 _ k1 _ k3 (by intro h; rw [h, k4] at k2; exact hne k2.symm) hf
      rw [k2, k4] at this
      exact hnd this
    · obtain ⟨k1, k2⟩ := hj.choose_spec
      intro hf
      have := (h b (hmem b hb hk)).2.2 _ (hR _ k1) (by rw [← hf]; exact (h1 _ k1).2)
      rw [k2] at this
      exact hnd this.symm
    · obtain ⟨k1, k2⟩ := hk.choose_spec
      intro hf
      have := (h a (hmem a ha hj)).2.2 _ (hR _ k1) (by rw [hf]; exact (h1 _ k1).2)
      rw [k2] at this
      exact hnd this
    · exact (h a (hmem a ha hj)).2.1 b (hmem b hb hk) hne hm

def LMok (W LM : ℕ) : Prop := ∀ c, LM.testBit c = true → c ∈ shifts W

theorem lane_ok {W LM X i : ℕ} (hLM : LMok W LM) {c : ℕ}
    (hv : (Nat.land (Nat.shiftRight X i) LM).testBit c = true) :
    c ∈ shifts W ∧ X.testBit (c + i) = true := by
  change ((X >>> i) &&& LM).testBit c = true at hv
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at hv
  exact ⟨hLM c hv.2, by rw [add_comm]; exact hv.1⟩

def idx (Q : List Blk) : Finset ℕ := (Q.map Blk.i).toFinset

theorem idx_cons (b : Blk) (Q : List Blk) : idx (b :: Q) = insert b.i (idx Q) := by
  simp [idx]

def QOK (S : ℕ → Block) (W : ℕ) (Q : List Blk) : Prop := ∀ b ∈ Q, KOK S W b.i b.K

/-- All members of the list are colorings. -/
def Vs (S : ℕ → Block) (st : Finset Block) (W : ℕ) (cs : List ℕ) (A : Finset ℕ) : Prop :=
  ∀ X ∈ cs, Valid S st W X A

theorem ext_spec {LM i K : ℕ} (hLM : LMok W LM) (hK : KOK S W i K) (cs : List ℕ) (A : Finset ℕ)
    (h : Vs S st W cs A) : Vs S st W (ext LM i K cs) (insert i A) := by
  induction cs with
  | nil => intro X hX; cases hX
  | cons X cs ih =>
    have ih := ih fun Y hY => h Y (List.mem_cons_of_mem _ hY)
    have key : ∀ n v, (∀ c, v.testBit c = true → c ∈ shifts W ∧ X.testBit (c + i) = true) →
        Vs S st W ((Nat.rec (fun _ => ext LM i K cs) (fun _ go v => pick (Nat.beq v 0)
          (ext LM i K cs) (Nat.xor X (Nat.land X (Nat.shiftLeft K (lgC v))) ::
            go (drop v (lgC v)))) n : ℕ → List ℕ) v) (insert i A) := by
      intro n
      induction n with
      | zero => intro v _; exact ih
      | succ n go =>
        intro v hv
        dsimp only
        rw [pick_eq]
        split_ifs with h0
        · exact ih
        · have h0 : v ≠ 0 := fun hv => h0 ((beq_iff _ _).mpr hv)
          obtain ⟨c1, c2⟩ := hv _ (lgC_bit v h0)
          intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY
          · exact place (h X List.mem_cons_self) i K _ hK c1 c2
          · refine go _ (fun c hc => hv c ?_) Y hY
            rw [drop_bit v _ (lgC_bit v h0)] at hc
            exact (Bool.and_eq_true _ _ ▸ hc).1
    exact key 6 _ fun c hc => lane_ok hLM hc

/- #### The number of free lanes -/

def cnt (W X i : ℕ) : ℕ := ((shifts W).filter fun l => X.testBit (l + i)).length

def digits (W X : ℕ) (b0 b1 b2 : ℕ) : Prop := ∀ i, cnt W X i =
  (b0.testBit i).toNat + 2 * (b1.testBit i).toNat + 4 * (b2.testBit i).toNat

theorem tally_spec {β : Type} (W X : ℕ) (k : ℕ → ℕ → ℕ → β) :
    ∃ b0 b1 b2, digits W X b0 b1 b2 ∧ tally W X k = k b0 b1 b2 := by
  refine ⟨_, _, _, ?_, rfl⟩
  intro i
  change _ = (Nat.testBit ((X ^^^ (X >>> W) ^^^ (X >>> (2*W))) ^^^
    ((X ^^^ (X >>> W) ^^^ (X >>> (2*W))) >>> (3*W))) i).toNat + 2 * (Nat.testBit
    ((((X &&& (X >>> W)) ||| ((X >>> (2*W)) &&& (X ^^^ (X >>> W)))) ^^^
      (((X &&& (X >>> W)) ||| ((X >>> (2*W)) &&& (X ^^^ (X >>> W)))) >>> (3*W))) ^^^
      ((X ^^^ (X >>> W) ^^^ (X >>> (2*W))) &&&
        ((X ^^^ (X >>> W) ^^^ (X >>> (2*W))) >>> (3*W)))) i).toNat + 4 * (Nat.testBit
    ((((X &&& (X >>> W)) ||| ((X >>> (2*W)) &&& (X ^^^ (X >>> W)))) &&&
      (((X &&& (X >>> W)) ||| ((X >>> (2*W)) &&& (X ^^^ (X >>> W)))) >>> (3*W))) |||
      (((X ^^^ (X >>> W) ^^^ (X >>> (2*W))) &&&
        ((X ^^^ (X >>> W) ^^^ (X >>> (2*W))) >>> (3*W))) &&&
      (((X &&& (X >>> W)) ||| ((X >>> (2*W)) &&& (X ^^^ (X >>> W)))) ^^^
      (((X &&& (X >>> W)) ||| ((X >>> (2*W)) &&& (X ^^^ (X >>> W)))) >>> (3*W))))) i).toNat
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight]
  have e1 : W + (3*W+i) = 4*W+i := by ring
  have e2 : 2*W + (3*W+i) = 5*W+i := by ring
  rw [e1, e2]
  change ([5*W, 4*W, 3*W, 2*W, W, 0].filter fun l => X.testBit (l+i)).length = _
  simp only [List.filter_cons, List.filter_nil, Nat.zero_add]
  generalize X.testBit (5*W+i) = x5
  generalize X.testBit (4*W+i) = x4
  generalize X.testBit (3*W+i) = x3
  generalize X.testBit (2*W+i) = x2
  generalize X.testBit (W+i) = x1
  generalize X.testBit i = x0
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> rfl

theorem shifts_nodup (hW : 0 < W) : (shifts W).Nodup := by
  change [5*W, 4*W, 3*W, 2*W, W, 0].Nodup
  simp
  omega

/-- The blocks which are still missing fit into the lanes, or they have few lanes. -/
theorem hall (hW : 0 < W) {X : ℕ} {A R : Finset ℕ} (h : Valid S st W X A) (hR : ∀ j ∈ R, j < W)
    (k : ℕ) (hc : #R ≤ k+1) (hk : ∀ j ∈ R, k ≤ cnt W X j) (hn : ¬ Col (fam S st (A ∪ R))) :
    #R = k+1 ∧ ∃ p : ℕ → Bool, ((shifts W).filter p).length = k ∧
      ∀ l ∈ shifts W, ∀ i ∈ R, X.testBit (l + i) = p l := by
  classical
  let t : R → Finset ℕ := fun i => ((shifts W).filter fun l => X.testBit (l + i)).toFinset
  have ht : ∀ i : R, #(t i) = cnt W X i := fun i =>
    List.toFinset_card_of_nodup ((shifts_nodup hW).filter _)
  have hno : ¬ ∀ s : Finset R, #s ≤ #(s.biUnion t) := by
    intro hs
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hs
    refine hn (spread h hR (fun i => if h : i ∈ R then f ⟨i, h⟩ else 0) ?_ ?_)
    · intro j hj
      have := hft ⟨j, hj⟩
      simp only [t, List.mem_toFinset, List.mem_filter] at this
      simpa only [dif_pos hj] using this
    · intro i hi j hj hne hij
      simp only [dif_pos hi, dif_pos hj] at hij
      exact absurd (congrArg Subtype.val (hf hij)) hne
  simp only [not_forall, not_le] at hno
  obtain ⟨s, hs⟩ := hno
  have hsne : s.Nonempty := by
    rw [nonempty_iff_ne_empty]; rintro rfl; simp at hs
  obtain ⟨i, hi⟩ := hsne
  have hsub : ∀ i ∈ s, t i ⊆ s.biUnion t := fun i hi => subset_biUnion_of_mem t hi
  have h1 : k ≤ #(s.biUnion t) := le_trans (by rw [ht]; exact hk i i.2) (card_le_card (hsub i hi))
  have h2 : #s ≤ #R := by
    have := card_le_univ s
    rwa [Fintype.card_coe] at this
  have hsR : #s = #R := by omega
  have hsu : s = univ := by
    apply eq_univ_of_card
    rw [hsR, Fintype.card_coe]
  have hk1 : #(s.biUnion t) = k := by omega
  have heq : ∀ i ∈ s, t i = s.biUnion t := fun i hi =>
    eq_of_subset_of_card_le (hsub i hi) (by rw [hk1, ht]; exact hk i i.2)
  refine ⟨by omega, fun l => X.testBit (l + i), ?_, ?_⟩
  · have := ht i
    rw [heq i hi, hk1] at this
    exact this.symm
  · intro l hl j hj
    have e : t ⟨j, hj⟩ = t i := by rw [heq i hi, heq ⟨j, hj⟩ (by rw [hsu]; exact mem_univ _)]
    have := Finset.ext_iff.mp e l
    simp only [t, List.mem_toFinset, List.mem_filter, hl, true_and] at this
    rw [Bool.eq_iff_iff]
    exact this

/- #### Lists of waiting blocks -/

def RowK (S : ℕ → Block) (W FULL : ℕ) (row : ℕ → ℕ) : Prop :=
  ∀ i < W, KOK S W i (Nat.land (row i) FULL)

def RowC (S : ℕ → Block) (W : ℕ) (row : ℕ → ℕ) : Prop :=
  ∀ i < W, ∀ j < W, #(S i ∩ S j) ≤ 1 → (Nat.shiftRight (row i) W).testBit j = true

theorem fam_erase (A R : Finset ℕ) (i : ℕ) (hi : i ∈ R) :
    insert i A ∪ R.erase i = A ∪ R := by
  rw [insert_union, ← union_insert, insert_erase hi]

section kids
variable {A : Finset ℕ} {FULL tag r : ℕ} {row : ℕ → ℕ} (Ok : ℕ → ℕ → Prop)
  (hOk : ∀ i np, i < W → Ok i (Nat.lor tag np) → Claim S st W (insert i A) np r)

def All (S : ℕ → Block) (W : ℕ) (Ok : ℕ → ℕ → Prop) (L : List Kid) : Prop :=
  ∀ e ∈ L, KOK S W e.i e.K ∧ Ok e.i e.np

def WF (S : ℕ → Block) (W : ℕ) (L : List Kid) : Prop := ∀ e ∈ L, KOK S W e.i e.K

include hOk

theorem step (i np rem : ℕ) (hi : i < W) (h : Ok i (Nat.lor tag np)) (R : Finset ℕ)
    (hR : ∀ j ∈ R, j < W ∧ rem.testBit j = true) (hc : #R ≤ r+1)
    (h2 : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → #(S i ∩ S j) ≤ 1) (hiR : i ∈ R)
    (hnp : ∀ j ∈ R, j ≠ i → np.testBit j = true) : Fine (fam S st (A ∪ R)) := by
  rw [← fam_erase A R i hiR]
  refine hOk i np hi h _ (fun j hj => ?_) (by rw [card_erase_of_mem hiR]; omega)
    fun a ha b hb => h2 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  exact ⟨(hR j (mem_of_mem_erase hj)).1, hnp j (mem_of_mem_erase hj) (ne_of_mem_erase hj)⟩

theorem kidsA_spec (h1 : RowK S W FULL row) (h2 : RowC S W row) (n : ℕ) (q rem : ℕ)
    (hq : Few W n q) (t : List Kid) :
    (WF S W t → WF S W (kidsA W FULL tag row n q rem t)) ∧
    ((∀ e ∈ kidsA W FULL tag row n q rem t, Ok e.i e.np) → (∀ e ∈ t, Ok e.i e.np) ∧
      ∀ R : Finset ℕ, (∀ j ∈ R, j < W ∧ rem.testBit j = true) → #R ≤ r+1 →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → #(S i ∩ S j) ≤ 1) → (∃ i ∈ R, q.testBit i = true) →
      Fine (fam S st (A ∪ R))) := by
  induction n generalizing q rem with
  | zero =>
    have : q = 0 := hq.zero
    subst this
    refine ⟨id, fun h => ⟨h, ?_⟩⟩
    rintro R - - - ⟨i, -, hi⟩
    simp at hi
  | succ n ih =>
    change (_ → WF S W (pick (Nat.beq q 0) t (⟨lgB q, Nat.land (row (lgB q)) FULL,
      Nat.lor tag (Nat.land (drop rem (lgB q)) (Nat.shiftRight (row (lgB q)) W))⟩ ::
        kidsA W FULL tag row n (drop q (lgB q)) (drop rem (lgB q)) t))) ∧
      ((∀ e ∈ (pick (Nat.beq q 0) t (⟨lgB q, Nat.land (row (lgB q)) FULL,
      Nat.lor tag (Nat.land (drop rem (lgB q)) (Nat.shiftRight (row (lgB q)) W))⟩ ::
        kidsA W FULL tag row n (drop q (lgB q)) (drop rem (lgB q)) t)), _) → _)
    rw [pick_eq]
    split_ifs with h0
    · rw [(beq_iff _ _).mp h0]
      refine ⟨id, fun h => ⟨h, ?_⟩⟩
      rintro R - - - ⟨i, -, hi⟩
      simp at hi
    · have h0 : q ≠ 0 := fun hv => h0 ((beq_iff _ _).mpr hv)
      have hi : lgB q < W := hq.lt (lgB_bit q h0)
      obtain ⟨i1, i2⟩ := ih (drop q (lgB q)) (drop rem (lgB q))
        (hq.drop (lgB_bit q h0))
      refine ⟨fun hw e he => ?_, fun h => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact h1 _ hi
        · exact i1 hw e he
      · obtain ⟨j1, j2⟩ := i2 fun e he => h e (List.mem_cons_of_mem _ he)
        refine ⟨j1, fun R hR hc hp hq' => ?_⟩
        by_cases hiR : lgB q ∈ R
        · refine step Ok hOk _ _ rem hi (h _ List.mem_cons_self) R hR hc hp hiR fun j hj hne => ?_
          change (drop rem (lgB q) &&& (row (lgB q)) >>> W).testBit j = true
          rw [Nat.testBit_and, Bool.and_eq_true]
          refine ⟨?_, h2 _ hi j (hR j hj).1 (hp _ hiR j hj (Ne.symm hne))⟩
          change (rem ^^^ one _).testBit j = true
          rw [Nat.testBit_xor, one_bit, (hR j hj).2, decide_eq_false (Ne.symm hne)]; rfl
        · refine j2 R (fun j hj => ⟨(hR j hj).1, ?_⟩) hc hp ?_
          · change (rem ^^^ one _).testBit j = true
            rw [Nat.testBit_xor, one_bit, (hR j hj).2,
              decide_eq_false (by rintro rfl; exact hiR hj)]; rfl
          · obtain ⟨i, h3, h4⟩ := hq'
            refine ⟨i, h3, ?_⟩
            rw [drop_bit q _ (lgB_bit q h0), h4, decide_eq_false (by rintro rfl; exact hiR h3)]; rfl

omit hOk in
theorem atl_spec (k x : ℕ) (R : Finset ℕ) (hR : ∀ j ∈ R, x.testBit j = true) (hc : k ≤ #R) :
    atl k x = true := by
  induction k generalizing x R with
  | zero => rfl
  | succ k ih =>
    change pick (Nat.beq x 0) false (atl k (drop x (lgB x))) = true
    rw [pick_eq]
    split_ifs with h0
    · rw [(beq_iff _ _).mp h0] at hR
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #R)
      simpa using hR j hj
    · have h0 : x ≠ 0 := fun hv => h0 ((beq_iff _ _).mpr hv)
      refine ih _ (R.erase (lgB x)) (fun j hj => ?_) ?_
      · rw [drop_bit x _ (lgB_bit x h0), hR j (mem_of_mem_erase hj),
          decide_eq_false (Ne.symm (ne_of_mem_erase hj))]; rfl
      · have := pred_card_le_card_erase (s := R) (a := lgB x)
        omega

theorem kidsW_spec (h1 : RowK S W FULL row) (tr : ℕ → ℕ) (n : ℕ) (q : ℕ)
    (hq : Few W n q) (t : List Kid) :
    (WF S W t → WF S W (kidsW FULL tag row tr r n q t)) ∧
    ((∀ e ∈ kidsW FULL tag row tr r n q t, Ok e.i e.np) → (∀ e ∈ t, Ok e.i e.np) ∧
      ∀ R : Finset ℕ, (∀ j ∈ R, j < W ∧ q.testBit j = true) → #R = r+1 →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → #(S i ∩ S j) ≤ 1) →
      (∀ i ∈ R, ∀ j ∈ R, i ≠ j → (tr (row i)).testBit j = true) →
      Fine (fam S st (A ∪ R))) := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := hq.zero
    subst this
    refine ⟨id, fun h => ⟨h, ?_⟩⟩
    intro R hR hc
    obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #R)
    simpa using (hR j hj).2
  | succ n ih =>
    change (_ → WF S W (pick (Nat.beq q 0) t (pick (atl r (Nat.land (drop q (lgB q))
      (tr (row (lgB q))))) (⟨lgB q, Nat.land (row (lgB q)) FULL,
      Nat.lor tag (Nat.land (drop q (lgB q)) (tr (row (lgB q))))⟩ ::
        kidsW FULL tag row tr r n (drop q (lgB q)) t)
        (kidsW FULL tag row tr r n (drop q (lgB q)) t)))) ∧
      ((∀ e ∈ (pick (Nat.beq q 0) t (pick (atl r (Nat.land (drop q (lgB q))
      (tr (row (lgB q))))) (⟨lgB q, Nat.land (row (lgB q)) FULL,
      Nat.lor tag (Nat.land (drop q (lgB q)) (tr (row (lgB q))))⟩ ::
        kidsW FULL tag row tr r n (drop q (lgB q)) t)
        (kidsW FULL tag row tr r n (drop q (lgB q)) t))), _) → _)
    rw [pick_eq]
    split_ifs with h0
    · rw [(beq_iff _ _).mp h0]
      refine ⟨id, fun h => ⟨h, ?_⟩⟩
      intro R hR hc
      obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #R)
      simpa using (hR j hj).2
    · have h0 : q ≠ 0 := fun hv => h0 ((beq_iff _ _).mpr hv)
      have hi : lgB q < W := hq.lt (lgB_bit q h0)
      obtain ⟨i1, i2⟩ := ih (drop q (lgB q)) (hq.drop (lgB_bit q h0))
      have hin : ∀ R : Finset ℕ, (∀ j ∈ R, j < W ∧ q.testBit j = true) →
          ∀ j ∈ R, j ≠ lgB q → (drop q (lgB q)).testBit j = true := by
        intro R hR j hj hne
        rw [drop_bit q _ (lgB_bit q h0), (hR j hj).2, decide_eq_false (Ne.symm hne)]; rfl
      have hnp : ∀ R : Finset ℕ, (∀ j ∈ R, j < W ∧ q.testBit j = true) →
          (∀ i ∈ R, ∀ j ∈ R, i ≠ j → (tr (row i)).testBit j = true) → lgB q ∈ R →
          ∀ j ∈ R, j ≠ lgB q → (Nat.land (drop q (lgB q))
            (tr (row (lgB q)))).testBit j = true := by
        intro R hR ht hiR j hj hne
        change Nat.testBit (drop q (lgB q) &&& tr (row (lgB q))) j = true
        rw [Nat.testBit_and, hin R hR j hj hne, ht _ hiR j hj (Ne.symm hne)]; rfl
      rw [pick_eq]
      split_ifs with ha
      · refine ⟨fun hw e he => ?_, fun h => ?_⟩
        · rcases List.mem_cons.mp he with rfl | he
          · exact h1 _ hi
          · exact i1 hw e he
        · obtain ⟨j1, j2⟩ := i2 fun e he => h e (List.mem_cons_of_mem _ he)
          refine ⟨j1, fun R hR hc hp ht => ?_⟩
          by_cases hiR : lgB q ∈ R
          · exact step Ok hOk _ _ q hi (h _ List.mem_cons_self) R hR hc.le hp hiR (hnp R hR ht hiR)
          · exact j2 R (fun j hj => ⟨(hR j hj).1, hin R hR j hj (by rintro rfl; exact hiR hj)⟩)
              hc hp ht
      · refine ⟨i1, fun h => ?_⟩
        obtain ⟨j1, j2⟩ := i2 h
        refine ⟨j1, fun R hR hc hp ht => ?_⟩
        by_cases hiR : lgB q ∈ R
        · refine absurd (atl_spec r _ (R.erase (lgB q)) (fun j hj => ?_) ?_) ha
          · exact hnp R hR ht hiR j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
          · rw [card_erase_of_mem hiR]; omega
        · exact j2 R (fun j hj => ⟨(hR j hj).1, hin R hR j hj (by rintro rfl; exact hiR hj)⟩)
            hc hp ht

omit hOk in
theorem split_spec (X : ℕ) (lf : ℕ → List Kid → List Kid) (n : ℕ) (G : Finset ℕ → Prop)
    (hlf : ∀ q < 2^n, ∀ t, (WF S W t → WF S W (lf q t)) ∧ ((∀ e ∈ lf q t, Ok e.i e.np) →
      (∀ e ∈ t, Ok e.i e.np) ∧ ∀ R, G R → (∀ j ∈ R, j < W ∧ q.testBit j = true) →
        Fine (fam S st (A ∪ R)))) (hG : ∀ R, G R → R.Nonempty)
    (Ls : List ℕ) (need q : ℕ) (hq : q < 2^n) (t : List Kid) :
    (WF S W t → WF S W (split X lf Ls need q t)) ∧ ((∀ e ∈ split X lf Ls need q t, Ok e.i e.np) →
      (∀ e ∈ t, Ok e.i e.np) ∧ ∀ R, G R → (∀ j ∈ R, j < W ∧ q.testBit j = true) →
      (∃ p : ℕ → Bool, (Ls.filter p).length = need ∧
        ∀ l ∈ Ls, ∀ i ∈ R, X.testBit (l + i) = p l) → Fine (fam S st (A ∪ R))) := by
  induction Ls generalizing need q t with
  | nil =>
    change (_ → WF S W (pick (Nat.beq need 0) (lf q t) t)) ∧
      ((∀ e ∈ pick (Nat.beq need 0) (lf q t) t, _) → _)
    rw [pick_eq]
    split_ifs with h0
    · exact ⟨(hlf q hq t).1, fun h => ⟨((hlf q hq t).2 h).1, fun R h1 h2 _ => ((hlf q hq t).2 h).2 R h1 h2⟩⟩
    · refine ⟨id, fun h => ⟨h, ?_⟩⟩
      rintro R - - ⟨p, hp, -⟩
      exact absurd ((beq_iff _ _).mpr hp.symm) h0
  | cons l Ls ih =>
    change (_ → WF S W (pick (Nat.beq q 0) t (pick (Nat.beq need 0) (lf q t)
      (split X lf Ls (need - 1) (Nat.land q (Nat.shiftRight X l))
        (split X lf Ls need (Nat.xor q (Nat.land q (Nat.shiftRight X l))) t))))) ∧
      ((∀ e ∈ pick (Nat.beq q 0) t (pick (Nat.beq need 0) (lf q t)
      (split X lf Ls (need - 1) (Nat.land q (Nat.shiftRight X l))
        (split X lf Ls need (Nat.xor q (Nat.land q (Nat.shiftRight X l))) t))), _) → _)
    have hb : ∀ j, (Nat.land q (Nat.shiftRight X l)).testBit j =
        (q.testBit j && X.testBit (l + j)) := by
      intro j
      change (q &&& X >>> l).testBit j = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
    have ha : Nat.land q (Nat.shiftRight X l) < 2^n := lt_of_le_of_lt Nat.and_le_left hq
    have hx : Nat.xor q (Nat.land q (Nat.shiftRight X l)) < 2^n := Nat.xor_lt_two_pow hq ha
    have hb' : ∀ j, (Nat.xor q (Nat.land q (Nat.shiftRight X l))).testBit j =
        (q.testBit j && !X.testBit (l + j)) := by
      intro j
      change (q ^^^ Nat.land q (Nat.shiftRight X l)).testBit j = _
      rw [Nat.testBit_xor, hb]
      cases q.testBit j <;> cases X.testBit (l + j) <;> rfl
    rw [pick_eq]
    split_ifs with h0
    · refine ⟨id, fun h => ⟨h, ?_⟩⟩
      intro R hR h1
      obtain ⟨j, hj⟩ := hG R hR
      have := (h1 j hj).2
      rw [(beq_iff _ _).mp h0] at this
      simp at this
    · rw [pick_eq]
      split_ifs with h3
      · exact ⟨(hlf q hq t).1, fun h => ⟨((hlf q hq t).2 h).1, fun R h1 h2 _ => ((hlf q hq t).2 h).2 R h1 h2⟩⟩
      · have h3 : need ≠ 0 := fun hv => h3 ((beq_iff _ _).mpr hv)
        obtain ⟨u1, u2⟩ := ih need _ hx t
        obtain ⟨v1, v2⟩ := ih (need - 1) _ ha
          (split X lf Ls need (Nat.xor q (Nat.land q (Nat.shiftRight X l))) t)
        refine ⟨fun h => v1 (u1 h), fun h => ?_⟩
        obtain ⟨w1, w2⟩ := v2 h
        obtain ⟨w3, w4⟩ := u2 w1
        refine ⟨w3, fun R hR h1 ⟨p, hp, hp2⟩ => ?_⟩
        by_cases hl : p l = true
        · refine w2 R hR (fun j hj => ⟨(h1 j hj).1, ?_⟩) ⟨p, ?_, fun l hl => hp2 l (List.mem_cons_of_mem _ hl)⟩
          · rw [hb, (h1 j hj).2, hp2 l List.mem_cons_self j hj, hl]; rfl
          · rw [List.filter_cons_of_pos hl, List.length_cons] at hp; omega
        · refine w4 R hR (fun j hj => ⟨(h1 j hj).1, ?_⟩) ⟨p, ?_, fun l hl => hp2 l (List.mem_cons_of_mem _ hl)⟩
          · rw [hb', (h1 j hj).2, hp2 l List.mem_cons_self j hj]; simpa using hl
          · rwa [List.filter_cons_of_neg hl] at hp

end kids

/- #### One step of the search -/

theorem mem_shifts_of_cnt {X i k : ℕ} (p : ℕ → Bool) (hp : ((shifts W).filter p).length = k)
    (h : ∀ l ∈ shifts W, X.testBit (l + i) = p l) : cnt W X i = k := by
  rw [← hp, cnt]
  congr 1
  exact List.filter_congr h

/- #### The last check -/

def BigOK (S : ℕ → Block) (st : Finset Block) (W : ℕ) (big : List ℕ → Bool) : Prop :=
  ∀ l : List ℕ, (∀ i ∈ l, i < W) → big l = true → Deg (fam S st l.toFinset) ∨ Cl (fam S st l.toFinset)

def ChkOK (S : ℕ → Block) (st : Finset Block) (W : ℕ) (chk : List ℕ → Bool) : Prop :=
  ∀ l : List ℕ, (∀ i ∈ l, i < W) → chk l = true → Fine (fam S st l.toFinset)

theorem lt_of_QOK {Q : List Blk} (hQ : QOK S W Q) : ∀ i ∈ Q.map Blk.i, i < W := by
  intro i hi
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hi
  exact (hQ b hb).1

theorem allBits_spec (p : ℕ → Bool) {W : ℕ} (n q : ℕ) (hq : Few W n q) (h : allBits p n q = true) (j : ℕ)
    (hj : q.testBit j = true) : p j = true := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := hq.zero
    subst this; simp at hj
  | succ n ih =>
    change pick (Nat.beq q 0) true (pick (p (lgB q)) (allBits p n (drop q (lgB q))) false)
      = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    · rw [(beq_iff _ _).mp h0] at hj; simp at hj
    · have h0 : q ≠ 0 := fun hv => h0 ((beq_iff _ _).mpr hv)
      rw [pick_eq] at h
      split_ifs at h with h1
      by_cases hjj : lgB q = j
      · rw [← hjj]; exact h1
      · exact ih _ (hq.drop (lgB_bit q h0)) h (by rw [drop_bit q _ (lgB_bit q h0), hj, decide_eq_false hjj]; rfl)

theorem everyK_spec (f : ℕ → ℕ → ℕ → Bool) (L : List Kid) (h : everyK f L = true) :
    ∀ e ∈ L, f e.i e.K e.np = true := by
  induction L with
  | nil => intro e he; cases he
  | cons a L ih =>
    change pick (f a.i a.K a.np) (everyK f L) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h0
    · exact ih h e he

theorem QOK_cons {Q : List Blk} (hQ : QOK S W Q) {i K : ℕ} (h : KOK S W i K) :
    QOK S W (⟨i, K⟩ :: Q) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact h
  · exact hQ b hb

theorem big_claim {big : List ℕ → Bool} (hbig : BigOK S st W big) (Q : List Blk) (hQ : QOK S W Q)
    (pool r : ℕ) (h : big (Q.map Blk.i) = true) : Claim S st W (idx Q) pool r := by
  intro R _ _ _
  exact fine_mono (fam_mono S st subset_union_left) (hbig _ (lt_of_QOK hQ) h)

theorem body_spec (hW : 0 < W) {FULL LM k : ℕ} {row : ℕ → ℕ} {big : List ℕ → Bool}
    {en mo : ℕ → ℕ → ℕ → ℕ} (hF : FULL = 2^W-1) (hLM : LMok W LM)
    (h1 : RowK S W FULL row) (h2 : RowC S W row) (hbig : BigOK S st W big) (hk : 1 ≤ k)
    (hen : ∀ b0 b1 b2 i, (en b0 b1 b2).testBit i = decide (k ≤ (b0.testBit i).toNat +
      2 * (b1.testBit i).toNat + 4 * (b2.testBit i).toNat))
    (hmo : ∀ b0 b1 b2 i, (mo b0 b1 b2).testBit i = decide (k+1 ≤ (b0.testBit i).toNat +
      2 * (b1.testBit i).toNat + 4 * (b2.testBit i).toNat))
    (sub : List Blk → ℕ → List ℕ → Bool)
    (hsub : ∀ Q pool cs, QOK S W Q → Vs S st W cs (idx Q) → sub Q pool cs = true →
      Claim S st W (idx Q) pool k)
    (Q : List Blk) (hQ : QOK S W Q) (pool : ℕ) (cs : List ℕ) (hcs : Vs S st W cs (idx Q))
    (h : body W FULL LM row en mo k sub big Q pool cs = true) :
    Claim S st W (idx Q) pool (k+1) := by
  classical
  cases cs with
  | nil => exact big_claim hbig Q hQ pool _ h
  | cons X rest =>
  obtain ⟨cs, hcse⟩ : ∃ cs, cs = X :: rest := ⟨_, rfl⟩
  have hX := hcs X List.mem_cons_self
  rw [← hcse] at hcs
  intro R hR hc hp
  by_contra hnf
  have hnc : ¬ Col (fam S st (idx Q ∪ R)) := fun h => hnf (Or.inl h)
  obtain ⟨b0, b1, b2, hd, ht⟩ := tally_spec W X (fun b0 b1 b2 => force (Nat.land pool FULL) fun pool =>
    lz (Nat.land pool (en b0 b1 b2)) fun pe => force (Nat.xor pool pe) fun lo =>
    force (Nat.xor pe (Nat.land pe (mo b0 b1 b2))) fun ex =>
    pick (Nat.beq (Nat.lor lo ex) 0) true
      (everyK (fun i K np => sub (⟨i, K⟩ :: Q) np (ext LM i K (X :: rest)))
        (kidsA W FULL 0 row W lo pool
          (split X (kidsW FULL 0 row (fun e => Nat.shiftRight e W) k W) (shifts W) k ex []))))
  have h := ht.symm.trans h
  obtain ⟨P, hP⟩ : ∃ P, P = Nat.land pool FULL := ⟨_, rfl⟩
  obtain ⟨pe, hpe⟩ : ∃ pe, pe = Nat.land P (en b0 b1 b2) := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = Nat.xor P pe := ⟨_, rfl⟩
  obtain ⟨ex, hex⟩ : ∃ ex, ex = Nat.xor pe (Nat.land pe (mo b0 b1 b2)) := ⟨_, rfl⟩
  dsimp only [force, lz] at h
  rw [← hP, ← hpe, ← hlo, ← hex, pick_eq, ← hcse] at h
  have hFb : ∀ j < W, FULL.testBit j = true := by
    intro j hj; rw [hF, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
  have hPb : ∀ j < W, P.testBit j = pool.testBit j := by
    intro j hj
    rw [hP]
    change (pool &&& FULL).testBit j = _
    rw [Nat.testBit_and, hFb j hj, Bool.and_true]
  have hpeb : ∀ j < W, pe.testBit j = (pool.testBit j && decide (k ≤ cnt W X j)) := by
    intro j hj
    rw [hpe]
    change (P &&& en b0 b1 b2).testBit j = _
    rw [Nat.testBit_and, hPb j hj, hen, hd j]
  have hlob : ∀ j < W, lo.testBit j = (pool.testBit j && !decide (k ≤ cnt W X j)) := by
    intro j hj
    rw [hlo]
    change (P ^^^ pe).testBit j = _
    rw [Nat.testBit_xor, hPb j hj, hpeb j hj]
    cases pool.testBit j <;> simp
  have hexb : ∀ j < W, ex.testBit j =
      (pool.testBit j && decide (k ≤ cnt W X j) && !decide (k+1 ≤ cnt W X j)) := by
    intro j hj
    rw [hex]
    change (pe ^^^ (pe &&& mo b0 b1 b2)).testBit j = _
    rw [Nat.testBit_xor, Nat.testBit_and, hpeb j hj, hmo, ← hd j]
    cases pool.testBit j <;> cases decide (k ≤ cnt W X j) <;> cases decide (k+1 ≤ cnt W X j) <;> rfl
  have hPlt : P < 2^W := by
    rw [hP]; refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [hF]; have := Nat.two_pow_pos W; omega
  have hpelt : pe < 2^W := by rw [hpe]; exact lt_of_le_of_lt Nat.and_le_left hPlt
  have hlolt : lo < 2^W := by rw [hlo]; exact Nat.xor_lt_two_pow hPlt hpelt
  have hexlt : ex < 2^W := by
    rw [hex]; exact Nat.xor_lt_two_pow hpelt (lt_of_le_of_lt Nat.and_le_left hpelt)
  -- the two ways to fail
  have hcase : (∃ i ∈ R, lo.testBit i = true) ∨ (#R = k+1 ∧ (∀ j ∈ R, j < W ∧ ex.testBit j = true) ∧
      ∃ p : ℕ → Bool, ((shifts W).filter p).length = k ∧
        ∀ l ∈ shifts W, ∀ i ∈ R, X.testBit (l + i) = p l) := by
    by_cases hlow : ∃ i ∈ R, lo.testBit i = true
    · exact Or.inl hlow
    · right
      have hge : ∀ j ∈ R, k ≤ cnt W X j := by
        intro j hj
        by_contra hn
        refine hlow ⟨j, hj, ?_⟩
        rw [hlob j (hR j hj).1, (hR j hj).2, decide_eq_false hn]; rfl
      obtain ⟨c1, p, c2, c3⟩ := hall hW hX (fun j hj => (hR j hj).1) k hc hge hnc
      refine ⟨c1, fun j hj => ⟨(hR j hj).1, ?_⟩, p, c2, c3⟩
      have := mem_shifts_of_cnt p c2 fun l hl => c3 l hl j hj
      rw [hexb j (hR j hj).1, (hR j hj).2, this]
      simp
  have hz : ¬ Nat.lor lo ex = 0 := by
    intro hz
    have hz : ∀ j, (lo ||| ex).testBit j = false := by
      intro j; change (Nat.lor lo ex).testBit j = false; rw [hz]; exact Nat.zero_testBit j
    rcases hcase with ⟨i, hi, hi2⟩ | ⟨c1, c2, -⟩
    · have := hz i; rw [Nat.testBit_or, hi2] at this; cases this
    · obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < #R)
      have := hz j; rw [Nat.testBit_or, (c2 j hj).2, Bool.or_true] at this; cases this
  rw [if_neg (fun h => hz ((beq_iff _ _).mp h))] at h
  -- the list of waiting blocks
  obtain ⟨tr, htr⟩ : ∃ tr, tr = fun e => Nat.shiftRight e W := ⟨_, rfl⟩
  rw [← htr] at h
  have hOk : ∀ i np, i < W → Claim S st W (insert i (idx Q)) (Nat.lor 0 np) k →
      Claim S st W (insert i (idx Q)) np k := by
    intro i np _ h
    have : Nat.lor 0 np = np := Nat.zero_or np
    rwa [this] at h
  obtain ⟨s1, s2⟩ := split_spec (S := S) (st := st) (W := W) (A := idx Q)
    (fun i np => Claim S st W (insert i (idx Q)) np k) X
    (kidsW FULL 0 row tr k W) W
    (fun R => #R = k+1 ∧ (∀ i ∈ R, ∀ j ∈ R, i ≠ j → #(S i ∩ S j) ≤ 1) ∧
      ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (tr (row i)).testBit j = true)
    (fun q hq t => ⟨(kidsW_spec (fun i np => Claim S st W (insert i (idx Q)) np k) hOk h1 tr W q (few_of_lt hq) t).1, fun h =>
      ⟨((kidsW_spec (fun i np => Claim S st W (insert i (idx Q)) np k) hOk h1 tr W q (few_of_lt hq) t).2 h).1, fun R hG hR =>
        ((kidsW_spec (fun i np => Claim S st W (insert i (idx Q)) np k) hOk h1 tr W q (few_of_lt hq) t).2 h).2 R hR hG.1 hG.2.1 hG.2.2⟩⟩)
    (fun R hG => card_pos.mp (by rw [hG.1]; omega)) (shifts W) k ex hexlt []
  obtain ⟨t1, t2⟩ := kidsA_spec (fun i np => Claim S st W (insert i (idx Q)) np k) hOk h1 h2 W lo P (few_of_lt hlolt)
    (split X (kidsW FULL 0 row tr k W) (shifts W) k ex [])
  have hwf := t1 (s1 (by intro e he; cases he))
  have hall : ∀ e ∈ kidsA W FULL 0 row W lo P (split X (kidsW FULL 0 row tr k W) (shifts W) k ex []),
      Claim S st W (insert e.i (idx Q)) e.np k := by
    intro e he
    have h3 := hsub _ _ _ (QOK_cons hQ (hwf e he)) (by
      rw [idx_cons]; exact ext_spec hLM (hwf e he) cs _ hcs) (everyK_spec _ _ h e he)
    rwa [idx_cons] at h3
  obtain ⟨u1, u2⟩ := t2 hall
  obtain ⟨-, v2⟩ := s2 u1
  rcases hcase with hl | ⟨c1, c2, p, c3, c4⟩
  · exact hnf (u2 R (fun j hj => ⟨(hR j hj).1, by rw [hPb j (hR j hj).1]; exact (hR j hj).2⟩) hc hp hl)
  · refine hnf (v2 R ⟨c1, hp, ?_⟩ c2 ⟨p, c3, c4⟩)
    intro i hi j hj hne
    rw [htr]
    exact h2 i (hR i hi).1 j (hR j hj).1 (hp i hi j hj hne)

/- #### The last two blocks -/

def Last (S : ℕ → Block) (st : Finset Block) (W : ℕ) (A : Finset ℕ) (np : ℕ) : Prop :=
  (np.testBit W = true → Fine (fam S st A)) ∧
    ∀ j < W, np.testBit j = true → Fine (fam S st (insert j A))

theorem N1_spec {FULL : ℕ} (hF : FULL = 2^W-1) (X j : ℕ) :
    (N1 W FULL X).testBit j = (decide (j < W) && !decide (1 ≤ cnt W X j)) := by
  obtain ⟨b0, b1, b2, hd, ht⟩ := tally_spec W X
    fun b0 b1 b2 => Nat.xor FULL (Nat.land (g1 b0 b1 b2) FULL)
  rw [N1, ht, hd j]
  change (FULL ^^^ ((b0 ||| (b1 ||| b2)) &&& FULL)).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, hF,
    Nat.testBit_two_pow_sub_one]
  cases decide (j < W) <;> cases b0.testBit j <;> cases b1.testBit j <;> cases b2.testBit j <;> rfl

theorem N2_spec {FULL : ℕ} (hF : FULL = 2^W-1) (X j : ℕ) :
    (N2 W FULL X).testBit j = (decide (j < W) && !decide (2 ≤ cnt W X j)) := by
  obtain ⟨b0, b1, b2, hd, ht⟩ := tally_spec W X
    fun b0 b1 b2 => Nat.xor FULL (Nat.land (g2 b0 b1 b2) FULL)
  rw [N2, ht, hd j]
  change (FULL ^^^ ((b1 ||| b2) &&& FULL)).testBit j = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hF, Nat.testBit_two_pow_sub_one]
  cases decide (j < W) <;> cases b0.testBit j <;> cases b1.testBit j <;> cases b2.testBit j <;> rfl

theorem exists_lane {X i : ℕ} (h : 1 ≤ cnt W X i) : ∃ c ∈ shifts W, X.testBit (c + i) = true := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (by exact h)
  exact ⟨l, List.mem_filter.mp hl⟩

/-- A second free lane. -/
theorem other_lane (hW : 0 < W) {X i : ℕ} (h : 2 ≤ cnt W X i) (c : ℕ) :
    ∃ d ∈ shifts W, X.testBit (d + i) = true ∧ d ≠ c := by
  by_contra hn
  have hs : ((shifts W).filter fun l => X.testBit (l + i)).toFinset ⊆ {c} := by
    intro d hd
    obtain ⟨d1, d2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hd)
    rw [mem_singleton]
    by_contra hne
    exact hn ⟨d, d1, d2, hne⟩
  have := card_le_card hs
  rw [List.toFinset_card_of_nodup ((shifts_nodup hW).filter _), card_singleton] at this
  unfold cnt at h
  omega

theorem two_col {Y i j c d : ℕ} {A : Finset ℕ} (hY : Valid S st W Y A) (hi : i < W) (hj : j < W)
    (hc : c ∈ shifts W) (hd : d ∈ shifts W) (h1 : Y.testBit (c + i) = true)
    (h2 : Y.testBit (d + j) = true) (hne : c ≠ d) : Col (fam S st (insert j (insert i A))) := by
  classical
  by_cases hij : i = j
  · subst hij
    have := spread (R := {i}) hY (by simpa using hi) (fun _ => c) (by simpa using ⟨hc, h1⟩) (by
      intro a ha b hb hne
      rw [mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hne)
    rw [insert_idem]
    rwa [union_comm, ← insert_eq] at this
  · have := spread (R := {i, j}) hY (by
      intro a ha
      rw [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption) (fun a => if a = i then c else d) (by
      intro a ha
      rw [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl
      · rw [if_pos rfl]; exact ⟨hc, h1⟩
      · rw [if_neg (Ne.symm hij)]; exact ⟨hd, h2⟩) (by
      intro a ha b hb hab hf
      rw [mem_insert, mem_singleton] at ha hb
      exfalso
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · rw [if_pos rfl, if_neg (Ne.symm hij)] at hf; exact hne hf
      · rw [if_pos rfl, if_neg (Ne.symm hij)] at hf; exact hne hf.symm
      · exact hab rfl)
    have e : insert j (insert i A) = A ∪ {i, j} := by ext x; simp; tauto
    rwa [e]

theorem one_col {Y i c : ℕ} {A : Finset ℕ} (hY : Valid S st W Y A) (hi : i < W)
    (hc : c ∈ shifts W) (h1 : Y.testBit (c + i) = true) : Col (fam S st (insert i A)) := by
  have := spread (R := {i}) hY (by simpa using hi) (fun _ => c) (by simpa using ⟨hc, h1⟩) (by
    intro a ha b hb hne
    rw [mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne)
  rwa [union_comm, ← insert_eq] at this

theorem Last_zero (A : Finset ℕ) : Last S st W A 0 := by
  constructor
  · intro h; rw [Nat.zero_testBit] at h; cases h
  · intro j _ h; rw [Nat.zero_testBit] at h; cases h

theorem same_col {Y i j c : ℕ} {A : Finset ℕ} (hY : Valid S st W Y A) (hi : i < W) (hj : j < W)
    (hc : c ∈ shifts W) (h1 : Y.testBit (c + i) = true)
    (h2 : Y.testBit (c + j) = true) (hd : Disjoint (S i) (S j)) :
    Col (fam S st (insert j (insert i A))) := by
  classical
  have := spread (R := {i, j}) hY (by
    intro a ha
    rw [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption) (fun _ => c) (by
    intro a ha
    rw [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact ⟨hc, h1⟩
    · exact ⟨hc, h2⟩) (by
    intro a ha b hb hab _
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hd
    · exact hd.symm
    · exact absurd rfl hab)
  have e : insert j (insert i A) = A ∪ {i, j} := by ext x; simp; tauto
  rwa [e]

theorem last_spec (hW : 0 < W) {FULL LM i : ℕ} (hF : FULL = 2^W-1) (hLM : LMok W LM)
    (hLM' : ∀ c ∈ shifts W, LM.testBit c = true) (K : ℕ)
    (hK : ∀ j < W, ¬ Disjoint (S i) (S j) → K.testBit j = true) (hi : i < W)
    {A : Finset ℕ} (fin : ℕ → Bool) (hfin : ∀ np, fin np = true → Last S st W (insert i A) np)
    (cs : List ℕ) (hcs : Vs S st W cs A) (np : ℕ) (h : last W FULL LM i K fin cs np = true) :
    Last S st W (insert i A) np := by
  induction cs generalizing np with
  | nil => exact hfin np h
  | cons X cs ih =>
    have ih := ih fun Y hY => hcs Y (List.mem_cons_of_mem _ hY)
    have hX := hcs X List.mem_cons_self
    change pick (bit (N2 W FULL X) i) (pick (bit (N1 W FULL X) i) (last W FULL LM i K fin cs np)
        (pick (Nat.beq (Nat.land np (Nat.land (N2 W FULL X) (Nat.lor (N1 W FULL X)
          (Nat.land K (Nat.shiftRight X (laneOf LM X i)))))) 0) true (last W FULL LM i K fin cs (Nat.land np
            (Nat.land (N2 W FULL X) (Nat.lor (N1 W FULL X) (Nat.land K (Nat.shiftRight X (laneOf LM X i)))))))))
      (pick (Nat.beq (Nat.land np (N1 W FULL X)) 0) true
        (last W FULL LM i K fin cs (Nat.land np (N1 W FULL X)))) = true at h
    have go : ∀ np', (pick (Nat.beq np' 0) true (last W FULL LM i K fin cs np')) = true →
        Last S st W (insert i A) np' := by
      intro np' h
      rw [pick_eq] at h
      split_ifs at h with h0
      · rw [(beq_iff _ _).mp h0]; exact Last_zero _
      · exact ih np' h
    have hrest : ∀ m, 1 ≤ cnt W X i → Last S st W (insert i A) (Nat.land np m) →
        (∀ j < W, m.testBit j = false → Col (fam S st (insert j (insert i A)))) →
        Last S st W (insert i A) np := by
      intro m hm hl hj
      obtain ⟨c, c1, c2⟩ := exists_lane hm
      refine ⟨fun _ => Or.inl (one_col hX hi c1 c2), fun j hjW hb => ?_⟩
      by_cases hmj : m.testBit j = true
      · refine hl.2 j hjW ?_
        change (np &&& m).testBit j = true
        rw [Nat.testBit_and, hb, hmj]; rfl
      · exact Or.inl (hj j hjW (by simpa using hmj))
    rw [pick_eq, bit_testBit, N2_spec hF, decide_eq_true hi] at h
    split_ifs at h with h2
    · rw [pick_eq, bit_testBit, N1_spec hF, decide_eq_true hi] at h
      split_ifs at h with h1
      · exact ih np h
      · have h1 : 1 ≤ cnt W X i := by
          by_contra hn; exact h1 (by rw [decide_eq_false hn]; rfl)
        refine hrest _ h1 (go _ h) fun j hj hm => ?_
        obtain ⟨c, c1, c2⟩ := exists_lane h1
        have hv : Nat.land (Nat.shiftRight X i) LM ≠ 0 := by
          intro hz
          have : ((X >>> i) &&& LM).testBit c = true := by
            rw [Nat.testBit_and, Nat.testBit_shiftRight, hLM' c c1, add_comm, c2]; rfl
          rw [show (X >>> i) &&& LM = 0 from hz] at this
          simp at this
        change (N2 W FULL X &&& (N1 W FULL X ||| (K &&& X >>> laneOf LM X i))).testBit j = false at hm
        rw [Nat.testBit_and, Nat.testBit_or, N1_spec hF, N2_spec hF, decide_eq_true hj,
          Nat.testBit_and, Nat.testBit_shiftRight] at hm
        by_cases h3 : 2 ≤ cnt W X j
        · obtain ⟨d, d1, d2, d3⟩ := other_lane hW h3 c
          exact two_col hX hi hj c1 d1 c2 d2 (Ne.symm d3)
        · by_cases h4 : 1 ≤ cnt W X j
          · obtain ⟨d, d1, d2⟩ := exists_lane h4
            by_cases hcd : c ≠ d
            · exact two_col hX hi hj c1 d1 c2 d2 hcd
            have hcd : c = d := not_not.mp hcd
            subst hcd
            by_cases hdis : Disjoint (S i) (S j)
            · exact same_col hX hi hj c1 c2 d2 hdis
            exfalso
            have hKj := hK j hj hdis
            simp only [h3, h4, decide_true, decide_false, Bool.not_false, Bool.not_true,
              Bool.and_self, Bool.true_and, Bool.false_or, Bool.and_false] at hm
            have e : laneOf LM X i = c := by
              by_contra hne
              obtain ⟨e1, e2⟩ := lane_ok hLM (lgC_bit _ hv)
              have : 2 ≤ cnt W X i := by
                have hs : ({c, laneOf LM X i} : Finset ℕ) ⊆
                    ((shifts W).filter fun l => X.testBit (l + i)).toFinset := by
                  intro d hd
                  rw [List.mem_toFinset, List.mem_filter]
                  rw [mem_insert, mem_singleton] at hd
                  rcases hd with rfl | rfl
                  · exact ⟨c1, c2⟩
                  · exact ⟨e1, e2⟩
                have := card_le_card hs
                rwa [card_pair (Ne.symm hne), List.toFinset_card_of_nodup
                  ((shifts_nodup hW).filter _)] at this
              rw [decide_eq_true this] at h2
              cases h2
            rw [e, d2, hKj] at hm
            cases hm
          · simp [h3, h4] at hm
    · have h2 : 2 ≤ cnt W X i := by
        by_contra hn; exact h2 (by rw [decide_eq_false hn]; rfl)
      refine hrest _ (by omega) (go _ h) fun j hj hm => ?_
      rw [N1_spec hF, decide_eq_true hj] at hm
      obtain ⟨d, d1, d2⟩ := exists_lane (X := X) (i := j) (by
        by_contra hn; rw [decide_eq_false hn] at hm; cases hm)
      obtain ⟨c, c1, c2, c3⟩ := other_lane hW h2 d
      exact two_col hX hi hj c1 d1 c2 d2 c3

theorem fin2_spec {FULL : ℕ} (hF : FULL = 2^W-1) {big chk : List ℕ → Bool}
    (hbig : BigOK S st W big) (hchk : ChkOK S st W chk) (Q : List Blk) (hQ : QOK S W Q)
    (i : ℕ) (hi : i < W) (np : ℕ) (h : fin2 W FULL big chk Q i np = true) :
    Last S st W (insert i (idx Q)) np := by
  have hlt : ∀ a ∈ i :: Q.map Blk.i, a < W := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hi
    · exact lt_of_QOK hQ a ha
  rw [fin2, pick_eq] at h
  split_ifs at h with h0
  · have := hbig _ hlt h0
    rw [List.toFinset_cons] at this
    exact ⟨fun _ => fine_mono (Subset.refl _) this,
      fun j _ _ => fine_mono (fam_mono S st (subset_insert _ _)) this⟩
  · rw [pick_eq] at h
    split_ifs at h with h1
    refine ⟨fun hb => ?_, fun j hj hb => ?_⟩
    · have h1 : np >>> W = 0 := (beq_iff _ _).mp h1
      have : (np >>> W).testBit 0 = true := by rw [Nat.testBit_shiftRight]; exact hb
      rw [h1] at this; simp at this
    · have := allBits_spec _ (W := W) W _ (few_of_lt <| by
        refine lt_of_le_of_lt Nat.and_le_right ?_
        rw [hF]; have := Nat.two_pow_pos W; omega) h j (by
          change (np &&& FULL).testBit j = true
          rw [Nat.testBit_and, hb, hF, Nat.testBit_two_pow_sub_one, decide_eq_true hj]; rfl)
      have := hchk _ (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact hj
        · exact hlt a ha) this
      rwa [List.toFinset_cons, List.toFinset_cons] at this

theorem pairs_spec {X LM : ℕ} {row : ℕ → ℕ} {A : Finset ℕ} (f : ℕ → ℕ → ℕ → Bool)
    (hf : ∀ i np, i < W → f i (row i) np = true → Last S st W (insert i A) np) (n : ℕ) (q : ℕ)
    (hq : Few W n q) (h : pairs W X LM row f n q = true) (i j : ℕ) (hj : j < W) (hij : j ≠ i)
    (hqi : q.testBit i = true) (hqj : q.testBit j = true)
    (h1 : (row i).testBit j = true ∧ (row j).testBit i = true)
    (h2 : (row i).testBit (W+j) = true ∧ (row j).testBit (W+i) = true)
    (h3 : X.testBit (laneOf LM X i + j) = true ∧ X.testBit (laneOf LM X j + i) = true)
    (hi : i < W) : Fine (fam S st (insert j (insert i A))) := by
  induction n generalizing q with
  | zero =>
    have : q = 0 := hq.zero
    subst this; simp at hqi
  | succ n ih =>
    have h0 : q ≠ 0 := by rintro rfl; simp at hqi
    obtain ⟨np, hnp⟩ : ∃ np, np = Nat.land (Nat.land (drop q (lgB q)) (row (lgB q)))
      (Nat.land (Nat.shiftRight (row (lgB q)) W)
        (Nat.shiftRight X (laneOf LM X (lgB q)))) := ⟨_, rfl⟩
    change pick (Nat.beq q 0) true (pick (Nat.beq (Nat.land (Nat.land (drop q (lgB q))
      (row (lgB q))) (Nat.land (Nat.shiftRight (row (lgB q)) W)
        (Nat.shiftRight X (laneOf LM X (lgB q))))) 0) (pairs W X LM row f n (drop q (lgB q)))
        (pick (f (lgB q) (row (lgB q)) (Nat.land (Nat.land (drop q (lgB q)) (row (lgB q)))
      (Nat.land (Nat.shiftRight (row (lgB q)) W)
        (Nat.shiftRight X (laneOf LM X (lgB q)))))) (pairs W X LM row f n (drop q (lgB q)))
          false)) = true at h
    rw [pick_eq, if_neg (fun h => h0 ((beq_iff _ _).mp h)), ← hnp] at h
    have hr : ∀ a, (drop q (lgB q)).testBit a = (q.testBit a && !decide (lgB q = a)) :=
      drop_bit q _ (lgB_bit q h0)
    have hb : ∀ a, np.testBit a = (((drop q (lgB q)).testBit a && (row (lgB q)).testBit a)
        && ((row (lgB q)).testBit (W+a) && X.testBit (laneOf LM X (lgB q) + a))) := by
      intro a
      rw [hnp]
      change ((drop q (lgB q) &&& row (lgB q)) &&& ((row (lgB q)) >>> W &&&
        X >>> laneOf LM X (lgB q))).testBit a = _
      rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight,
        Nat.testBit_shiftRight]
    have hrec : pairs W X LM row f n (drop q (lgB q)) = true := by
      rw [pick_eq] at h
      split_ifs at h with h4
      · exact h
      · rw [pick_eq] at h
        split_ifs at h
        exact h
    have hfn : np ≠ 0 → f (lgB q) (row (lgB q)) np = true := by
      intro h5
      rw [pick_eq, if_neg (fun h => h5 ((beq_iff _ _).mp h)), pick_eq] at h
      split_ifs at h with h6
      exact h6
    by_cases ei : lgB q = i
    · have hbj : np.testBit j = true := by
        rw [hb, hr, ei, hqj, h1.1, h2.1, h3.1, decide_eq_false (Ne.symm hij)]; rfl
      have := (hf _ np (hq.lt (lgB_bit q h0)) (hfn (by rintro h; rw [h] at hbj; simp at hbj))).2 j hj hbj
      rwa [ei] at this
    · by_cases ej : lgB q = j
      · have hbi : np.testBit i = true := by
          rw [hb, hr, ej, hqi, h1.2, h2.2, h3.2, decide_eq_false hij]; rfl
        have := (hf _ np (hq.lt (lgB_bit q h0)) (hfn (by rintro h; rw [h] at hbi; simp at hbi))).2 i hi hbi
        rwa [ej, insert_comm] at this
      · exact ih _ (hq.drop (lgB_bit q h0)) hrec (by rw [hr, hqi, decide_eq_false ei]; rfl)
          (by rw [hr, hqj, decide_eq_false ej]; rfl)

/- #### The three levels -/

section nodes
variable (hW : 0 < W) {FULL LM : ℕ} {row : ℕ → ℕ} {big chk : List ℕ → Bool}
  (hF : FULL = 2^W-1) (hLM : LMok W LM) (hLM' : ∀ c ∈ shifts W, LM.testBit c = true)
  (h1 : RowK S W FULL row) (h2 : RowC S W row) (hbig : BigOK S st W big) (hchk : ChkOK S st W chk)
include hW hF hLM hLM' h1 h2 hbig hchk

theorem node2_spec (Q : List Blk) (pool : ℕ) (cs : List ℕ) (hQ : QOK S W Q)
    (hcs : Vs S st W cs (idx Q)) (h : node2 W FULL LM row big chk Q pool cs = true) :
    Claim S st W (idx Q) pool 2 := by
  classical
  cases cs with
  | nil => exact big_claim hbig Q hQ pool _ h
  | cons X rest =>
  have hX := hcs X List.mem_cons_self
  have hrest : Vs S st W rest (idx Q) := fun Y hY => hcs Y (List.mem_cons_of_mem _ hY)
  obtain ⟨P, hP⟩ : ∃ P, P = Nat.land pool FULL := ⟨_, rfl⟩
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = Nat.land P (N1 W FULL X) := ⟨_, rfl⟩
  obtain ⟨ex, hex⟩ : ∃ ex, ex = Nat.xor (Nat.land P (N2 W FULL X)) lo := ⟨_, rfl⟩
  change pick (pairs W X LM row (fun i K np => last W FULL LM i K (fin2 W FULL big chk Q i) rest np) W
    (Nat.xor (Nat.land (Nat.land pool FULL) (N2 W FULL X)) (Nat.land (Nat.land pool FULL)
      (N1 W FULL X)))) (everyK (fun i K np => last W FULL LM i K (fin2 W FULL big chk Q i) rest np)
        (kidsA W FULL (one W) row W (Nat.land (Nat.land pool FULL) (N1 W FULL X))
          (Nat.land pool FULL) [])) false = true at h
  rw [← hP, ← hlo, ← hex, pick_eq] at h
  split_ifs at h with h3
  have hPb : ∀ j < W, P.testBit j = pool.testBit j := by
    intro j hj
    rw [hP]
    change (pool &&& FULL).testBit j = _
    rw [Nat.testBit_and, hF, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true]
  have hlob : ∀ j < W, lo.testBit j = (pool.testBit j && !decide (1 ≤ cnt W X j)) := by
    intro j hj
    rw [hlo]
    change (P &&& N1 W FULL X).testBit j = _
    rw [Nat.testBit_and, hPb j hj, N1_spec hF, decide_eq_true hj, Bool.true_and]
  have hexb : ∀ j < W, cnt W X j = 1 → pool.testBit j = true → ex.testBit j = true := by
    intro j hj hc hp
    rw [hex]
    change ((P &&& N2 W FULL X) ^^^ lo).testBit j = _
    rw [Nat.testBit_xor, hlob j hj, Nat.testBit_and, hPb j hj, N2_spec hF, decide_eq_true hj, hc, hp]
    rfl
  have hPlt : P < 2^W := by
    rw [hP]; refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [hF]; have := Nat.two_pow_pos W; omega
  have hlolt : lo < 2^W := by rw [hlo]; exact lt_of_le_of_lt Nat.and_le_left hPlt
  have hexlt : ex < 2^W := by
    rw [hex]; exact Nat.xor_lt_two_pow (lt_of_le_of_lt Nat.and_le_left hPlt) hlolt
  have hlast : ∀ i K np, i < W → (∀ j < W, ¬ Disjoint (S i) (S j) → K.testBit j = true) →
      last W FULL LM i K (fin2 W FULL big chk Q i) rest np = true →
      Last S st W (insert i (idx Q)) np := fun i K np hi hK h =>
    last_spec hW hF hLM hLM' K hK hi _ (fun np h => fin2_spec hF hbig hchk Q hQ i hi np h) rest hrest np h
  have hOk : ∀ i np, i < W → Last S st W (insert i (idx Q)) (Nat.lor (one W) np) →
      Claim S st W (insert i (idx Q)) np 1 := by
    intro i np hi ⟨k1, k2⟩ R hR hc hp
    have hb : ∀ j, (Nat.lor (one W) np).testBit j = (decide (W = j) || np.testBit j) := by
      intro j; change (one W ||| np).testBit j = _; rw [Nat.testBit_or, one_bit]
    rcases Finset.card_le_one_iff_subset_singleton.mp hc with ⟨j, hj⟩
    rcases subset_singleton_iff.mp hj with rfl | rfl
    · rw [union_empty]; exact k1 (by rw [hb]; simp)
    · obtain ⟨j1, j2⟩ := hR j (mem_singleton_self j)
      rw [union_comm, ← insert_eq]
      exact k2 j j1 (by rw [hb, j2, Bool.or_true])
  obtain ⟨t1, t2⟩ := kidsA_spec (S := S) (st := st) (W := W) (A := idx Q)
    (fun i np => Last S st W (insert i (idx Q)) np) hOk h1 h2 W lo P (few_of_lt hlolt) []
  have hwf := t1 (by intro e he; cases he)
  obtain ⟨-, u2⟩ := t2 fun e he => hlast _ _ _ (hwf e he).1 (hwf e he).2 (everyK_spec _ _ h e he)
  have hrow : ∀ a < W, ∀ b < W, ¬ Disjoint (S a) (S b) → (row a).testBit b = true := by
    intro a ha b hb hk
    have := (h1 a ha).2 b hb hk
    change (row a &&& FULL).testBit b = true at this
    rw [Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1
  intro R hR hc hp
  by_contra hnf
  have hnc : ¬ Col (fam S st (idx Q ∪ R)) := fun h => hnf (Or.inl h)
  have hlow : ¬ ∃ i ∈ R, lo.testBit i = true := fun hl =>
    hnf (u2 R (fun j hj => ⟨(hR j hj).1, by rw [hPb j (hR j hj).1]; exact (hR j hj).2⟩) hc hp hl)
  have hge : ∀ j ∈ R, 1 ≤ cnt W X j := by
    intro j hj
    by_contra hn
    refine hlow ⟨j, hj, ?_⟩
    rw [hlob j (hR j hj).1, (hR j hj).2, decide_eq_false hn]; rfl
  obtain ⟨c1, p, c2, c3⟩ := hall hW hX (fun j hj => (hR j hj).1) 1 hc hge hnc
  obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp c1
  have mi : i ∈ ({i, j} : Finset ℕ) := by simp
  have mj : j ∈ ({i, j} : Finset ℕ) := by simp
  obtain ⟨hiW, hpi⟩ := hR i mi
  obtain ⟨hjW, hpj⟩ := hR j mj
  have hcn : ∀ a ∈ ({i, j} : Finset ℕ), cnt W X a = 1 := fun a ha =>
    mem_shifts_of_cnt p c2 fun l hl => c3 l hl a ha
  obtain ⟨l, hl⟩ := List.exists_mem_of_length_pos (by omega : 0 < ((shifts W).filter p).length)
  obtain ⟨l1, l2⟩ := List.mem_filter.mp hl
  have hk : ¬ Disjoint (S i) (S j) := by
    intro hd
    refine hnc (spread hX (fun a ha => (hR a ha).1) (fun _ => l)
      (fun a ha => ⟨l1, (c3 l l1 a ha).trans l2⟩) ?_)
    intro a ha b hb hab _
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hd
    · exact hd.symm
    · exact absurd rfl hab
  have hcom : ∀ a < W, ∀ b < W, #(S a ∩ S b) ≤ 1 → (row a).testBit (W+b) = true := by
    intro a ha b hb hk
    have := h2 a ha b hb hk
    change ((row a) >>> W).testBit b = true at this
    rwa [Nat.testBit_shiftRight] at this
  have hlane : ∀ a ∈ ({i, j} : Finset ℕ), ∀ b ∈ ({i, j} : Finset ℕ),
      X.testBit (laneOf LM X a + b) = true := by
    intro a ha b hb
    have hv : Nat.land (Nat.shiftRight X a) LM ≠ 0 := by
      intro hz
      have : ((X >>> a) &&& LM).testBit l = true := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, hLM' l l1, add_comm, c3 l l1 a ha, l2]; rfl
      rw [show (X >>> a) &&& LM = 0 from hz] at this
      simp at this
    obtain ⟨e1, e2⟩ := lane_ok hLM (lgC_bit _ hv)
    have := c3 _ e1 a ha
    rw [e2] at this
    exact (c3 _ e1 b hb).trans this.symm
  have := pairs_spec (S := S) (st := st) (A := idx Q) _
    (fun a np ha => hlast a (row a) np ha (hrow a ha)) W ex (few_of_lt hexlt) h3 i j hjW
    (Ne.symm hij) (hexb i hiW (hcn i mi) hpi) (hexb j hjW (hcn j mj) hpj)
    ⟨hrow i hiW j hjW hk, hrow j hjW i hiW fun h => hk h.symm⟩
    ⟨hcom i hiW j hjW (hp i mi j mj hij), hcom j hjW i hiW (hp j mj i mi (Ne.symm hij))⟩
    ⟨hlane i mi j mj, hlane j mj i mi⟩ hiW
  refine hnf ?_
  have e : idx Q ∪ {i, j} = insert j (insert i (idx Q)) := by ext x; simp; tauto
  rwa [e]

theorem node3_spec (Q : List Blk) (pool : ℕ) (cs : List ℕ) (hQ : QOK S W Q)
    (hcs : Vs S st W cs (idx Q)) (h : node3 W FULL LM row big chk Q pool cs = true) :
    Claim S st W (idx Q) pool 3 := by
  refine body_spec hW hF hLM h1 h2 hbig (by decide) ?_ ?_ _
    (node2_spec hW hF hLM hLM' h1 h2 hbig hchk) Q hQ pool cs hcs h
  · intro b0 b1 b2 i
    change (b1 ||| b2).testBit i = _
    rw [Nat.testBit_or]
    cases b0.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;> rfl
  · intro b0 b1 b2 i
    change (b2 ||| (b1 &&& b0)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and]
    cases b0.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;> rfl

theorem node4_spec (Q : List Blk) (pool : ℕ) (cs : List ℕ) (hQ : QOK S W Q)
    (hcs : Vs S st W cs (idx Q)) (h : node4 W FULL LM row big chk Q pool cs = true) :
    Claim S st W (idx Q) pool 4 := by
  refine body_spec hW hF hLM h1 h2 hbig (by decide) ?_ ?_ _
    (node3_spec hW hF hLM hLM' h1 h2 hbig hchk) Q hQ pool cs hcs h
  · intro b0 b1 b2 i
    change (b2 ||| (b1 &&& b0)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and]
    cases b0.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;> rfl
  · intro b0 b1 b2 i
    change b2.testBit i = _
    cases b0.testBit i <;> cases b1.testBit i <;> cases b2.testBit i <;> rfl

end nodes
end sound

/- ### Packed tables -/

def pack (s : Nat) (l : List Nat) : Nat :=
  List.rec 0 (fun a _ ih => Nat.add (Nat.shiftLeft ih s) a) l

def get (s M T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul s i)) M

theorem pack_bit (s : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < 2^s) (i j : ℕ) (hj : j < s) :
    (pack s l).testBit (s*i + j) = (l.getD i 0).testBit j := by
  induction l generalizing i with
  | nil => simp [pack]
  | cons a l ih =>
    change (((pack s l) <<< s) + a).testBit (s*i+j) = _
    rw [Nat.shiftLeft_eq, mul_comm (pack s l),
      Nat.testBit_two_pow_mul_add _ (hl a List.mem_cons_self)]
    cases i with
    | zero => rw [if_pos (by omega)]; simp
    | succ i =>
      have : s * (i+1) + j = s + (s*i+j) := by ring
      rw [if_neg (by omega), this, Nat.add_sub_cancel_left,
        ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))]
      simp

theorem get_bit (s : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < 2^s) (i j : ℕ) :
    (get s (2^s-1) (pack s l) i).testBit j = (l.getD i 0).testBit j := by
  change (((pack s l) >>> (s*i)) &&& (2^s-1)).testBit j = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases hj : j < s
  · rw [decide_eq_true hj, Bool.and_true, pack_bit s l hl i j hj]
  · rw [decide_eq_false hj, Bool.and_false]
    symm
    apply Nat.testBit_lt_two_pow
    have h1 : l.getD i 0 < 2^s := by
      rw [List.getD_eq_getElem?_getD]
      rcases h : l[i]? with _ | a
      · exact Nat.two_pow_pos s
      · exact hl a (List.mem_of_getElem? h)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (not_lt.mp hj))

theorem get_pack (s : ℕ) (l : List ℕ) (hl : ∀ a ∈ l, a < 2^s) (i : ℕ) :
    get s (2^s-1) (pack s l) i = l.getD i 0 := Nat.eq_of_testBit_eq (get_bit s l hl i)

/-- The numbers of the blocks which contain the point `p`. -/
def has (U : List Nat) (p : Nat) : Nat :=
  List.rec 0 (fun m _ ih => Nat.add (Nat.mul 2 ih) (Nat.land (Nat.shiftRight m p) 1)) U

theorem has_bit (U : List ℕ) (p j : ℕ) : (has U p).testBit j = (U.getD j 0).testBit p := by
  induction U generalizing j with
  | nil => simp [has]
  | cons m U ih =>
    have h1 : (m >>> p) &&& 1 = (m.testBit p).toNat := by
      rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
    change (2 * has U p + ((m >>> p) &&& 1)).testBit j = _
    rw [h1]
    cases j with
    | zero => cases h : m.testBit p <;> simp [h, Nat.testBit_zero, Nat.add_mod]
    | succ j =>
      rw [Nat.testBit_succ]
      have : (2 * has U p + (m.testBit p).toNat) / 2 = has U p := by
        cases m.testBit p <;> simp <;> omega
      rw [this, ih]; simp

theorem has_lt (U : List ℕ) (p : ℕ) : has U p < 2^U.length := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [has_bit, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  simp

def rowLoop (FULL W : Nat) (Hs : List Nat) : Nat → Nat → Nat → Nat :=
  List.rec (fun _ o t => Nat.lor o (Nat.shiftLeft (Nat.xor FULL t) W)) (fun h _ ih m o t =>
    force (Nat.shiftRight m 1) fun m' => pick (Nat.beq (Nat.land m 1) 0) (ih m' o t)
      (force (Nat.lor t (Nat.land o h)) fun t' => force (Nat.lor o h) fun o' => ih m' o' t')) Hs

theorem rowLoop_spec (W : ℕ) (Hs : List ℕ) (hH : ∀ h ∈ Hs, h < 2^W) (m o t : ℕ) (ho : o < 2^W)
    (ht : t < 2^W) : ∃ o' t', o' < 2^W ∧ t' < 2^W ∧
      rowLoop (2^W-1) W Hs m o t = o' ||| (((2^W-1) ^^^ t') <<< W) ∧
      (∀ j, o.testBit j = true → o'.testBit j = true) ∧
      (∀ j p, p < Hs.length → m.testBit p = true → (Hs.getD p 0).testBit j = true →
        o'.testBit j = true) ∧
      ∀ j, t'.testBit j = true → t.testBit j = true ∨
        (o.testBit j = true ∧ ∃ p < Hs.length, m.testBit p = true ∧ (Hs.getD p 0).testBit j = true) ∨
        ∃ p < Hs.length, ∃ q < Hs.length, p ≠ q ∧ (m.testBit p = true ∧ (Hs.getD p 0).testBit j = true) ∧
          m.testBit q = true ∧ (Hs.getD q 0).testBit j = true := by
  induction Hs generalizing m o t with
  | nil => exact ⟨o, t, ho, ht, rfl, fun j h => h, fun j p hp => by simp at hp, fun j h => Or.inl h⟩
  | cons h Hs ih =>
    have hH' : ∀ h ∈ Hs, h < 2^W := fun a ha => hH a (List.mem_cons_of_mem _ ha)
    have hh := hH h List.mem_cons_self
    have hs : ∀ p, (m >>> 1).testBit p = m.testBit (p+1) := by
      intro p; rw [Nat.testBit_shiftRight, add_comm]
    have h0 : Nat.beq (Nat.land m 1) 0 = !m.testBit 0 := by
      have e : Nat.land m 1 = (m.testBit 0).toNat := by
        change m &&& 1 = _; rw [Nat.and_one_is_mod, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
      rw [e]; cases m.testBit 0 <;> rfl
    change ∃ o' t', _ ∧ _ ∧ pick (Nat.beq (Nat.land m 1) 0) (rowLoop (2^W-1) W Hs (m >>> 1) o t)
      (rowLoop (2^W-1) W Hs (m >>> 1) (o ||| h) (t ||| (o &&& h))) = _ ∧ _
    rw [h0, pick_eq]
    by_cases hb : m.testBit 0 = true
    · rw [if_neg (by simp [hb])]
      obtain ⟨o', t', a1, a2, a3, a4, a5, a6⟩ := ih hH' (m >>> 1) (o ||| h) (t ||| (o &&& h))
        (Nat.or_lt_two_pow ho hh) (Nat.or_lt_two_pow ht (lt_of_le_of_lt Nat.and_le_left ho))
      refine ⟨o', t', a1, a2, a3, fun j hj => a4 j (by rw [Nat.testBit_or, hj]; rfl), ?_, ?_⟩
      · intro j p hp hm hj
        cases p with
        | zero => exact a4 j (by rw [Nat.testBit_or]; simp at hj; simp [hj])
        | succ p => exact a5 j p (by simpa using hp) (by rw [hs]; exact hm) (by simpa using hj)
      · intro j hj
        rcases a6 j hj with h1 | ⟨h1, p, hp, h2, h3⟩ | ⟨p, hp, q, hq, hne, ⟨h1, h2⟩, h3, h4⟩
        · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at h1
          rcases h1 with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl ⟨h1, 0, by simp, hb, by simpa using h2⟩)
        · rw [Nat.testBit_or, Bool.or_eq_true] at h1
          rcases h1 with h1 | h1
          · exact Or.inr (Or.inl ⟨h1, p+1, by simpa using hp, by rw [← hs]; exact h2, by simpa using h3⟩)
          · exact Or.inr (Or.inr ⟨0, by simp, p+1, by simpa using hp, by omega,
              ⟨hb, by simpa using h1⟩, by rw [← hs]; exact h2, by simpa using h3⟩)
        · exact Or.inr (Or.inr ⟨p+1, by simpa using hp, q+1, by simpa using hq, by omega,
            ⟨by rw [← hs]; exact h1, by simpa using h2⟩, by rw [← hs]; exact h3, by simpa using h4⟩)
    · rw [if_pos (by simpa using hb)]
      obtain ⟨o', t', a1, a2, a3, a4, a5, a6⟩ := ih hH' (m >>> 1) o t ho ht
      refine ⟨o', t', a1, a2, a3, a4, ?_, ?_⟩
      · intro j p hp hm hj
        cases p with
        | zero => exact absurd hm hb
        | succ p => exact a5 j p (by simpa using hp) (by rw [hs]; exact hm) (by simpa using hj)
      · intro j hj
        rcases a6 j hj with h1 | ⟨h1, p, hp, h2, h3⟩ | ⟨p, hp, q, hq, hne, ⟨h1, h2⟩, h3, h4⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl ⟨h1, p+1, by simpa using hp, by rw [← hs]; exact h2, by simpa using h3⟩)
        · exact Or.inr (Or.inr ⟨p+1, by simpa using hp, q+1, by simpa using hq, by omega,
            ⟨by rw [← hs]; exact h1, by simpa using h2⟩, by rw [← hs]; exact h3, by simpa using h4⟩)

def thirteen : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]

theorem mem_thirteen (i : Nat) : i ∈ thirteen ↔ i < 13 := by
  simp only [thirteen, List.mem_cons, List.not_mem_nil, or_false]; omega

def Sof (U : List ℕ) (i : ℕ) : Block := D (U.getD i 0)

theorem getD_has (U : List ℕ) (p : ℕ) (hp : p < 13) :
    (thirteen.map (has U)).getD p 0 = has U p := by
  interval_cases p <;> rfl

/-- What a row says about the block with mask `m`. -/
theorem row_spec (U : List ℕ) (m : ℕ) :
    rowLoop (2^U.length-1) U.length (thirteen.map (has U)) m 0 0 < 2^(2*U.length) ∧
    (∀ j < U.length, ¬ Disjoint (D m) (Sof U j) → (Nat.land (rowLoop (2^U.length-1) U.length
      (thirteen.map (has U)) m 0 0) (2^U.length-1)).testBit j = true) ∧
    ∀ j < U.length, #(D m ∩ Sof U j) ≤ 1 → (Nat.shiftRight (rowLoop (2^U.length-1) U.length
      (thirteen.map (has U)) m 0 0) U.length).testBit j = true := by
  obtain ⟨o, t, h1, h2, h3, -, h5, h6⟩ := rowLoop_spec U.length (thirteen.map (has U)) (by
    intro h hh; obtain ⟨p, -, rfl⟩ := List.mem_map.mp hh; exact has_lt U p) m 0 0
    (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  rw [h3]
  have hx : (2^U.length-1) ^^^ t < 2^U.length := Nat.xor_lt_two_pow (by
    have := Nat.two_pow_pos U.length; omega) h2
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.or_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))) ?_
    rw [Nat.shiftLeft_eq, two_mul, pow_add]
    exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)
  · intro j hj hd
    obtain ⟨p, hp1, hp2⟩ := not_disjoint_iff.mp hd
    change ((o ||| _) &&& _).testBit j = true
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Nat.testBit_or]
    rw [h5 j p (by simp [thirteen]) ((mem_D _ _).mp hp1) (by
      rw [getD_has U p p.isLt, has_bit]; exact (mem_D _ _).mp hp2)]
    rfl
  · intro j hj hc
    change ((o ||| (((2^U.length-1) ^^^ t) <<< U.length)) >>> U.length).testBit j = true
    rw [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel_left,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hj]
    have ht : t.testBit j = false := by
      by_contra hn
      rw [Bool.not_eq_false] at hn
      rcases h6 j hn with h | ⟨h, -⟩ | ⟨p, hp, q, hq, hne, ⟨k1, k2⟩, k3, k4⟩
      · simp at h
      · simp at h
      · have hp : p < 13 := by simpa [thirteen] using hp
        have hq : q < 13 := by simpa [thirteen] using hq
        rw [getD_has U p hp, has_bit] at k2
        rw [getD_has U q hq, has_bit] at k4
        have : ({⟨p, hp⟩, ⟨q, hq⟩} : Finset (Fin 13)) ⊆ D m ∩ Sof U j := by
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact mem_inter.mpr ⟨(mem_D _ _).mpr k1, (mem_D _ _).mpr k2⟩
          · rw [mem_singleton] at hx; subst hx
            exact mem_inter.mpr ⟨(mem_D _ _).mpr k3, (mem_D _ _).mpr k4⟩
        have := card_le_card this
        rw [card_pair (by simpa using hne)] at this
        omega
    rw [ht]
    simp

/- ### Checks for a complete family -/

theorem D_inj {a b : ℕ} (ha : a < 2^13) (hb : b < 2^13) (h : D a = D b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 13
  · have := Finset.ext_iff.mp h ⟨i, hi⟩
    rw [mem_D, mem_D] at this
    exact Bool.eq_iff_iff.mpr this
  · have : 2^13 ≤ 2^i := Nat.pow_le_pow_right (by decide) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha this), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb this)]

def famD (l : List ℕ) : Finset Block := (l.map D).toFinset

theorem mem_famD (l : List ℕ) (b : Block) : b ∈ famD l ↔ ∃ m ∈ l, D m = b := by
  simp [famD]

def every {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ ih => pick (f a) ih false) l

theorem every_iff {α : Type} (f : α → Bool) (l : List α) : every f l = true ↔ ∀ a ∈ l, f a = true := by
  induction l with
  | nil => simp [every]
  | cons a l ih =>
    change pick (f a) (every f l) false = true ↔ _
    rw [pick_eq]
    cases h : f a <;> simp [h, ih]

def some' {α : Type} (f : α → Bool) (l : List α) : Bool :=
  List.rec false (fun a _ ih => pick (f a) true ih) l

theorem some_iff {α : Type} (f : α → Bool) (l : List α) : some' f l = true ↔ ∃ a ∈ l, f a = true := by
  induction l with
  | nil => simp [some']
  | cons a l ih =>
    change pick (f a) true (some' f l) = true ↔ _
    rw [pick_eq]
    cases h : f a <;> simp [h, ih]

def meets (a b : Nat) : Bool := pick (Nat.beq (Nat.land a b) 0) false (pick (Nat.beq a b) false true)

theorem meets_spec {a b : ℕ} (ha : a < 2^13) (h : meets a b = true) : a ≠ b ∧ (D a ∩ D b).Nonempty := by
  rw [meets, pick_eq, pick_eq] at h
  split_ifs at h with h1 h2
  refine ⟨fun h => h2 ((beq_iff _ _).mpr h), ?_⟩
  have h1 : a &&& b ≠ 0 := fun h => h1 ((beq_iff _ _).mpr h)
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h1
  rw [Nat.testBit_and, Bool.and_eq_true] at hi
  have hi13 : i < 13 := by
    by_contra hn
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))] at hi
    exact absurd hi.1 (by simp)
  exact ⟨⟨i, hi13⟩, mem_inter.mpr ⟨(mem_D _ _).mpr hi.1, (mem_D _ _).mpr hi.2⟩⟩

/-- `k` further blocks of `l` which meet each other and the blocks of `ch`; `n` is the length of `l`. -/
def clq (l : List Nat) : List Nat → Nat → Nat → Bool :=
  List.rec (fun _ k _ => Nat.beq k 0) (fun b _ ih ch k n => pick (Nat.beq k 0) true
    (pick (Nat.ble k n) (force (Nat.sub n 1) fun n' =>
      pick (every (meets b) ch) (pick (ih (b :: ch) (Nat.sub k 1) n') true (ih ch k n')) (ih ch k n'))
        false)) l

theorem clq_spec (l ch : List ℕ) (k n : ℕ) (hl : ∀ a ∈ l, a < 2^13) (h : clq l ch k n = true) :
    ∃ c : List ℕ, c.length = k ∧ (∀ a ∈ c, a ∈ l) ∧ c.Pairwise (fun a b => meets a b = true) ∧
      ∀ a ∈ c, ∀ b ∈ ch, meets a b = true := by
  induction l generalizing ch k n with
  | nil =>
    have : k = 0 := (beq_iff _ _).mp h
    exact ⟨[], this ▸ rfl, by simp, List.Pairwise.nil, by simp⟩
  | cons b l ih =>
    have hl' : ∀ a ∈ l, a < 2^13 := fun a ha => hl a (List.mem_cons_of_mem _ ha)
    change pick (Nat.beq k 0) true (pick (Nat.ble k n) (pick (every (meets b) ch)
      (pick (clq l (b :: ch) (k-1) (n-1)) true (clq l ch k (n-1))) (clq l ch k (n-1))) false) = true at h
    have go : clq l ch k (n-1) = true → ∃ c : List ℕ, c.length = k ∧ (∀ a ∈ c, a ∈ b :: l) ∧
        c.Pairwise (fun a b => meets a b = true) ∧ ∀ a ∈ c, ∀ b ∈ ch, meets a b = true := by
      intro h
      obtain ⟨c, h1, h2, h3, h4⟩ := ih ch k (n-1) hl' h
      exact ⟨c, h1, fun a ha => List.mem_cons_of_mem _ (h2 a ha), h3, h4⟩
    rw [pick_eq] at h
    split_ifs at h with h0
    · exact ⟨[], ((beq_iff _ _).mp h0).symm ▸ rfl, by simp, List.Pairwise.nil, by simp⟩
    · have h0 : k ≠ 0 := fun h => h0 ((beq_iff _ _).mpr h)
      rw [pick_eq] at h
      split_ifs at h with h1
      rw [pick_eq] at h
      split_ifs at h with h2
      · rw [pick_eq] at h
        split_ifs at h with h3
        · obtain ⟨c, c1, c2, c3, c4⟩ := ih (b :: ch) (k-1) (n-1) hl' h3
          rw [every_iff] at h2
          have hsym : ∀ x y, meets x y = true → meets y x = true := by
            intro x y h
            have e1 : Nat.land y x = Nat.land x y := Nat.land_comm y x
            have e2 : Nat.beq y x = Nat.beq x y := by
              rw [Bool.eq_iff_iff, beq_iff, beq_iff]; exact eq_comm
            rw [meets, e1, e2]; exact h
          refine ⟨b :: c, by rw [List.length_cons, c1]; omega, ?_, ?_, ?_⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (c2 a ha)
          · exact List.pairwise_cons.mpr ⟨fun a ha => hsym _ _ (c4 a ha b List.mem_cons_self), c3⟩
          · intro a ha x hx
            rcases List.mem_cons.mp ha with rfl | ha
            · exact h2 x hx
            · exact c4 a ha x (List.mem_cons_of_mem _ hx)
        · exact go h
      · exact go h

theorem clq_Cl (l : List ℕ) (n : ℕ) (hl : ∀ a ∈ l, a < 2^13) (h : clq l [] 7 n = true) :
    Cl (famD l) := by
  obtain ⟨c, h1, h2, h3, -⟩ := clq_spec l [] 7 n hl h
  have h4 : (c.map D).Pairwise fun a b => a ≠ b ∧ (a ∩ b).Nonempty := by
    rw [List.pairwise_map]
    refine h3.imp_of_mem fun {a b} ha hb h => ?_
    obtain ⟨k1, k2⟩ := meets_spec (hl a (h2 a ha)) h
    exact ⟨fun h => k1 (D_inj (hl a (h2 a ha)) (hl b (h2 b hb)) h), k2⟩
  refine ⟨famD c, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp hb
    exact (mem_famD _ _).mpr ⟨m, h2 m hm, rfl⟩
  · rw [famD, List.toFinset_card_of_nodup (h4.imp fun h => h.1), List.length_map, h1]
  · intro a ha b hb hne
    have hsymm : Std.Symm fun a b : Block => a ≠ b ∧ (a ∩ b).Nonempty :=
      ⟨fun a b h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
    exact (h4.forall (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hne).2

def nd (l : List Nat) : Bool := List.rec true (fun a l ih =>
  pick (some' (Nat.beq a) l) false ih) l

theorem nd_spec (l : List ℕ) (h : nd l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    change pick (some' (Nat.beq a) l) false (nd l) = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    refine List.nodup_cons.mpr ⟨fun ha => h0 ((some_iff _ _).mpr ⟨a, ha, Nat.beq_refl a⟩), ih h⟩

theorem nodup_D {l : List ℕ} (h : l.Nodup) (hl : ∀ a ∈ l, a < 2^13) : (l.map D).Nodup :=
  List.Nodup.map_on (fun a ha b hb h => D_inj (hl a ha) (hl b hb) h) h

theorem bit_eq (m i : Nat) : bit m i = m.testBit i := by
  have : Nat.land (Nat.shiftRight m i) 1 = (m.testBit i).toNat := by
    change (m >>> i) &&& 1 = _
    rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  rw [bit, this]; cases m.testBit i <;> rfl

def count (f : Nat → Bool) (l : List Nat) : Nat :=
  List.rec 0 (fun a _ ih => pick (f a) (Nat.add ih 1) ih) l

theorem count_eq (f : ℕ → Bool) (l : List ℕ) : count f l = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (count f l + 1) (count f l) = _
    rw [pick_eq, ih, List.filter_cons]
    split_ifs <;> simp

/-- The number of blocks with a property, from the list of masks. -/
theorem card_famD {l : List ℕ} (h : l.Nodup) (hl : ∀ a ∈ l, a < 2^13) (P : Block → Prop)
    [DecidablePred P] (f : ℕ → Bool) (hf : ∀ m ∈ l, f m = true → P (D m)) :
    count f l ≤ #((famD l).filter P) := by
  rw [count_eq]
  have h1 : ((l.filter f).map D).Nodup :=
    nodup_D (h.filter f) fun a ha => hl a (List.mem_of_mem_filter ha)
  rw [← List.length_map (f := D), ← List.toFinset_card_of_nodup h1]
  apply card_le_card
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  obtain ⟨m1, m2⟩ := List.mem_filter.mp hm
  exact mem_filter.mpr ⟨(mem_famD _ _).mpr ⟨m, m1, rfl⟩, hf m m1 m2⟩

def deg6 (l : List Nat) : Bool := pick (nd l)
  (some' (fun i => Nat.ble 6 (count (fun m => bit m i) l)) thirteen) false

theorem deg6_spec (l : List ℕ) (hl : ∀ a ∈ l, a < 2^13) (h : deg6 l = true) : Deg (famD l) := by
  rw [deg6, pick_eq] at h
  split_ifs at h with h0
  obtain ⟨i, hi, h⟩ := (some_iff _ _).mp h
  have hi := (mem_thirteen i).mp hi
  refine ⟨⟨i, hi⟩, le_trans (Nat.le_of_ble_eq_true h) (card_famD (nd_spec l h0) hl _ _ ?_)⟩
  intro m _ hm
  rw [bit_eq] at hm
  exact (mem_D _ _).mpr hm

def big (l : List Nat) : Bool := pick (clq l [] 7 13) true (deg6 l)

theorem big_spec (l : List ℕ) (hl : ∀ a ∈ l, a < 2^13) (h : big l = true) :
    Deg (famD l) ∨ Cl (famD l) := by
  rw [big, pick_eq] at h
  split_ifs at h with h0
  · exact Or.inr (clq_Cl l 13 hl h0)
  · exact Or.inl (deg6_spec l hl h)

/- #### Labels -/

def dig (q i : Nat) : Nat := Nat.land (Nat.shiftRight q (Nat.mul 4 i)) 15

def image (q : Nat) (J : List Nat) : Nat := List.rec 0 (fun j _ ih => Nat.lor (one (dig q j)) ih) J

theorem image_bit (q : Nat) (J : List Nat) (c : Nat) :
    (image q J).testBit c = true ↔ ∃ j ∈ J, dig q j = c := by
  induction J with
  | nil => simp [image]
  | cons j J ih =>
    change (one (dig q j) ||| image q J).testBit c = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, one_bit]
    simp

def isPerm (q : Nat) : Bool := Nat.beq (image q thirteen) 8191

theorem isPerm_spec (q : ℕ) (h : isPerm q = true) :
    ∃ σ : Equiv.Perm (Fin 13), ∀ i : Fin 13, (σ i : ℕ) = dig q i := by
  have hlt : ∀ i < 13, dig q i < 13 := by
    intro i hi
    by_contra hn
    have hb := (image_bit q thirteen (dig q i)).mpr ⟨i, (mem_thirteen i).mpr hi, rfl⟩
    have hl : 8191 < 2^(dig q i) :=
      lt_of_lt_of_le (by decide : 8191 < 2^13) (Nat.pow_le_pow_right (by decide) (not_lt.mp hn))
    rw [(beq_iff _ _).mp h, Nat.testBit_lt_two_pow hl] at hb
    cases hb
  have hsurj : Function.Surjective fun i : Fin 13 => (⟨dig q i, hlt i i.isLt⟩ : Fin 13) := by
    intro c
    have hb : (8191 : Nat).testBit c = true := by
      change (2^13-1).testBit c = true
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true c.isLt]
    rw [← (beq_iff _ _).mp h, image_bit] at hb
    obtain ⟨i, hi, he⟩ := hb
    exact ⟨⟨i, (mem_thirteen i).mp hi⟩, Fin.ext he⟩
  exact ⟨Equiv.ofBijective _ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, fun _ => rfl⟩

def colOf (cs : List Nat) (m : Nat) : Nat :=
  List.rec 13 (fun e _ ih => pick (Nat.beq (Nat.shiftRight e 4) m) (Nat.land e 15) ih) cs

def labOK (l : List Nat) (q : Nat) (cs : List Nat) : Bool :=
  pick (isPerm q) (pick (every (fun b => force (colOf cs b) fun c => every (fun i =>
    pick (bit b i) (some' (fun j => pick (Nat.beq (Nat.mod (Nat.add (dig q i) (dig q j)) 13) c)
      (some' (fun a => pick (bit a i) (bit a j) false) l) false) thirteen) true) thirteen) l)
    (every (fun a => every (fun b => pick (Nat.beq a b) true (pick (Nat.beq (Nat.land a b) 0) true
      (pick (Nat.beq (colOf cs a) (colOf cs b)) false (Nat.ble (Nat.add (colOf cs a) 1) 13)))) l) l)
      false) false

theorem labOK_spec (l : List ℕ) (q : ℕ) (cs : List ℕ) (h : labOK l q cs = true) :
    Lab (famD l) := by
  classical
  rw [labOK, pick_eq] at h
  split_ifs at h with h0
  rw [pick_eq] at h
  split_ifs at h with h1
  obtain ⟨σ, hσ⟩ := isPerm_spec q h0
  let c : Block → Fin 13 := fun b => if h : ∃ m ∈ l, D m = b then Fin.ofNat 13 (colOf cs h.choose) else 0
  have hc : ∀ b ∈ famD l, ∃ m ∈ l, D m = b ∧ c b = Fin.ofNat 13 (colOf cs m) := by
    intro b hb
    have hb := (mem_famD _ _).mp hb
    exact ⟨hb.choose, hb.choose_spec.1, hb.choose_spec.2, dif_pos hb⟩
  refine ⟨σ, c, ?_, ?_⟩
  · intro b hb i hi
    obtain ⟨m, hm, rfl, h2⟩ := hc b hb
    have h3 : every (fun i => pick (bit m i) (some' (fun j => pick (Nat.beq (Nat.mod (Nat.add
      (dig q i) (dig q j)) 13) (colOf cs m)) (some' (fun a => pick (bit a i) (bit a j) false) l)
        false) thirteen) true) thirteen = true := (every_iff _ _).mp h1 m hm
    have h3 := (every_iff _ _).mp h3 i ((mem_thirteen _).mpr i.isLt)
    rw [bit_eq, (mem_D _ _).mp hi, pick_eq, if_pos rfl] at h3
    obtain ⟨j, hj, h4⟩ := (some_iff _ _).mp h3
    rw [pick_eq] at h4
    split_ifs at h4 with h5
    obtain ⟨a, ha, h6⟩ := (some_iff _ _).mp h4
    rw [pick_eq] at h6
    split_ifs at h6 with h7
    have hj := (mem_thirteen _).mp hj
    rw [bit_eq] at h6 h7
    refine ⟨⟨j, hj⟩, ?_, D a, (mem_famD _ _).mpr ⟨a, ha, rfl⟩, (mem_D _ _).mpr h7, (mem_D _ _).mpr h6⟩
    rw [h2]
    apply Fin.ext
    have h5 : (dig q i + dig q j) % 13 = colOf cs m := (beq_iff _ _).mp h5
    rw [Fin.val_add, hσ, hσ]
    change (dig q i + dig q j) % 13 = colOf cs m % 13
    rw [← h5, Nat.mod_mod]
  · intro a ha b hb hne hm
    obtain ⟨m, hm1, rfl, h2⟩ := hc a ha
    obtain ⟨n, hn1, rfl, h3⟩ := hc b hb
    have key : ∀ m ∈ l, ∀ n ∈ l, D m ≠ D n → (D m ∩ D n).Nonempty →
        colOf cs m ≠ colOf cs n ∧ colOf cs m < 13 := by
      intro m hm1 n hn1 hne hm
      have h4 := (every_iff _ _).mp ((every_iff _ _).mp h m hm1) n hn1
      rw [pick_eq, if_neg (fun h => hne (congrArg D ((beq_iff _ _).mp h))), pick_eq, if_neg, pick_eq] at h4
      · split_ifs at h4 with h5
        exact ⟨fun h => h5 ((beq_iff _ _).mpr h), Nat.le_of_ble_eq_true h4⟩
      · intro h
        obtain ⟨i, hi⟩ := hm
        obtain ⟨i1, i2⟩ := mem_inter.mp hi
        have h : m &&& n = 0 := (beq_iff _ _).mp h
        have h6 : (m &&& n).testBit i = true := by
          rw [Nat.testBit_and, (mem_D _ _).mp i1, (mem_D _ _).mp i2]; rfl
        rw [h] at h6; simp at h6
    obtain ⟨k1, k2⟩ := key m hm1 n hn1 hne hm
    obtain ⟨-, k3⟩ := key n hn1 m hm1 (Ne.symm hne) (by rw [inter_comm]; exact hm)
    rw [h2, h3]
    intro h
    have := congrArg Fin.val h
    change colOf cs m % 13 = colOf cs n % 13 at this
    rw [Nat.mod_eq_of_lt k2, Nat.mod_eq_of_lt k3] at this
    exact k1 this

/-- A label is a list with the numbering of the points and the colors of the blocks. -/
def labels (labs : List (List Nat)) (l : List Nat) : Bool :=
  some' (fun lb => List.rec false (fun q cs _ => labOK l q cs) lb) labs

def chk (labs : List (List Nat)) (l : List Nat) : Bool := pick (big l) true (labels labs l)

theorem chk_spec (labs : List (List ℕ)) (l : List ℕ) (hl : ∀ a ∈ l, a < 2^13)
    (h : chk labs l = true) : Fine (famD l) := by
  rw [chk, pick_eq] at h
  split_ifs at h with h0
  · exact fine_mono (Subset.refl _) (big_spec l hl h0)
  · obtain ⟨lb, -, h⟩ := (some_iff _ _).mp h
    cases lb with
    | nil => cases h
    | cons q cs => exact Or.inr (Or.inl (labOK_spec l q cs h))

/- ### States of the search -/

/-- The position of the two blocks with four points: disjoint; both contain `0`; they meet and one
contains `0`; they meet and none contains `0`. -/
def Ty (κ : ℕ) (a b : Block) : Prop := (κ = 1 → ¬ (a ∩ b).Nonempty) ∧
  (κ = 2 → (0 : Fin 13) ∈ a ∧ (0 : Fin 13) ∈ b) ∧
  (κ = 3 → (a ∩ b).Nonempty ∧ ((0 : Fin 13) ∈ a ↔ (0 : Fin 13) ∉ b)) ∧
  (κ = 4 → (a ∩ b).Nonempty ∧ (0 : Fin 13) ∉ a ∧ (0 : Fin 13) ∉ b)

structure Hyp (κ : ℕ) (F : Finset Block) : Prop where
  size : ∀ b ∈ F, #b = 3 ∨ #b = 4
  lin : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → #(a ∩ b) ≤ 1
  deg : ∀ v : Fin 13, #(F.filter fun b => v ∈ b) ≤ 5
  star : #(F.filter fun b => (0 : Fin 13) ∈ b) = 5
  two : #(F.filter fun b => #b = 4) = 2
  lo : 9 ≤ #F
  hi : #F ≤ 13
  typ : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → #a = 4 → #b = 4 → Ty κ a b

variable {κ : ℕ}

def Good (F : Finset Block) : Prop := Col F ∨ Lab F ∨ Cl F

theorem Hyp.good {F : Finset Block} (h : Hyp κ F) (hF : Fine F) : Good F := by
  rcases hF with h1 | h1 | ⟨v, hv⟩ | h1
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · have := h.deg v; omega
  · exact Or.inr (Or.inr h1)

def StateOK (κ : ℕ) (P pool : List ℕ) : Prop := ∀ F, Hyp κ F → famD P ⊆ F → F ⊆ famD P ∪ famD pool → Good F

/- #### Renaming the points -/

def mv (σ : Equiv.Perm (Fin 13)) (b : Block) : Block := b.map σ.toEmbedding

theorem mem_mv (σ : Equiv.Perm (Fin 13)) (b : Block) (x : Fin 13) : x ∈ mv σ b ↔ σ.symm x ∈ b := by
  rw [mv, Finset.mem_map_equiv]

theorem mv_symm (σ : Equiv.Perm (Fin 13)) (b : Block) : mv σ (mv σ.symm b) = b := by
  ext x; rw [mem_mv, mem_mv]; simp

theorem mv_symm' (σ : Equiv.Perm (Fin 13)) (b : Block) : mv σ.symm (mv σ b) = b := by
  ext x; rw [mem_mv, mem_mv]; simp

theorem mv_inj (σ : Equiv.Perm (Fin 13)) : Function.Injective (mv σ) :=
  Function.LeftInverse.injective (mv_symm' σ)

theorem mv_inter (σ : Equiv.Perm (Fin 13)) (a b : Block) : mv σ a ∩ mv σ b = mv σ (a ∩ b) := by
  ext x; simp [mem_mv]

theorem card_mv (σ : Equiv.Perm (Fin 13)) (b : Block) : #(mv σ b) = #b := card_map _

theorem card_filter_mv (σ : Equiv.Perm (Fin 13)) (F : Finset Block) (P Q : Block → Prop)
    [DecidablePred P] [DecidablePred Q] (h : ∀ b, P (mv σ b) ↔ Q b) :
    #((F.image (mv σ)).filter P) = #(F.filter Q) := by
  rw [filter_image, card_image_of_injective _ (mv_inj σ)]
  congr 1
  exact filter_congr fun b _ => h b

theorem Hyp.mv {F : Finset Block} (h : Hyp κ F) (σ : Equiv.Perm (Fin 13)) (h0 : σ 0 = 0) :
    Hyp κ (F.image (mv σ)) := by
  have hc := card_image_of_injective F (mv_inj σ)
  refine ⟨?_, ?_, ?_, ?_, ?_, by rw [hc]; exact h.lo, by rw [hc]; exact h.hi, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    rw [card_mv]; exact h.size a ha
  · intro a ha b hb hne
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    clear ha
    rename' ha' => ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    clear hb
    rename' hb' => hb
    rw [mv_inter, card_mv]
    exact h.lin a ha b hb fun h => hne (congrArg _ h)
  · intro v
    rw [card_filter_mv σ F _ (fun b => σ.symm v ∈ b) fun b => mem_mv σ b v]
    exact h.deg _
  · rw [card_filter_mv σ F _ (fun b => (0 : Fin 13) ∈ b) fun b => by
      rw [mem_mv]
      have : σ.symm 0 = 0 := by rw [Equiv.symm_apply_eq, h0]
      rw [this]]
    exact h.star
  · rw [card_filter_mv σ F _ (fun b => #b = 4) fun b => by rw [card_mv]]
    exact h.two
  · intro a ha b hb hne h1 h2
    obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
    clear ha
    rename' ha' => ha
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    clear hb
    rename' hb' => hb
    rw [card_mv] at h1 h2
    have h3 := h.typ a ha b hb (fun h => hne (congrArg _ h)) h1 h2
    have k0 : ∀ c, (0 : Fin 13) ∈ StarSearch.mv σ c ↔ (0 : Fin 13) ∈ c := by
      intro c
      rw [mem_mv, show σ.symm 0 = 0 by rw [Equiv.symm_apply_eq, h0]]
    have k1 : (StarSearch.mv σ a ∩ StarSearch.mv σ b).Nonempty ↔ (a ∩ b).Nonempty := by
      rw [mv_inter, ← card_pos, card_mv, card_pos]
    simpa only [Ty, k0, k1] using h3

theorem Good.mv {F : Finset Block} (h : Good F) (σ : Equiv.Perm (Fin 13)) :
    Good (F.image (mv σ)) := by
  rcases h with ⟨T, c, h1, h2, h3⟩ | ⟨q, c, h1, h2⟩ | ⟨K, h1, h2, h3⟩
  · refine Or.inl ⟨T, fun b => c (StarSearch.mv σ.symm b), h1, ?_, ?_⟩
    · intro a ha
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      clear ha
      rename' ha' => ha
      dsimp only; rw [mv_symm']; exact h2 a ha
    · intro a ha b hb hne hm
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      clear ha
      rename' ha' => ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      clear hb
      rename' hb' => hb
      dsimp only; rw [mv_symm', mv_symm']
      rw [mv_inter] at hm
      exact h3 a ha b hb (fun h => hne (congrArg _ h)) (by simpa [StarSearch.mv] using hm)
  · refine Or.inr (Or.inl ⟨σ.symm.trans q, fun b => c (StarSearch.mv σ.symm b), ?_, ?_⟩)
    · intro b hb i hi
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      clear hb
      rename' hb' => hb
      rw [mem_mv] at hi
      obtain ⟨j, h4, a, ha, h5, h6⟩ := h1 b hb _ hi
      refine ⟨σ j, ?_, StarSearch.mv σ a, mem_image_of_mem _ ha, (mem_mv _ _ _).mpr h5,
        (mem_mv _ _ _).mpr (by simpa using h6)⟩
      dsimp only; rw [mv_symm']; simpa using h4
    · intro a ha b hb hne hm
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      clear ha
      rename' ha' => ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      clear hb
      rename' hb' => hb
      dsimp only; rw [mv_symm', mv_symm']
      rw [mv_inter] at hm
      exact h2 a ha b hb (fun h => hne (congrArg _ h)) (by simpa [StarSearch.mv] using hm)
  · refine Or.inr (Or.inr ⟨K.image (StarSearch.mv σ), image_subset_image h1, ?_, ?_⟩)
    · rw [card_image_of_injective _ (mv_inj σ), h2]
    · intro a ha b hb hne
      obtain ⟨a, ha', rfl⟩ := mem_image.mp ha
      clear ha
      rename' ha' => ha
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      clear hb
      rename' hb' => hb
      rw [mv_inter]
      simpa [StarSearch.mv] using h3 a ha b hb fun h => hne (congrArg _ h)

/-- The image of a mask under a numbering given by its digits. -/
def act (g m : Nat) : Nat :=
  List.rec 0 (fun i _ ih => pick (bit m i) (Nat.lor (one (dig g i)) ih) ih) thirteen

theorem act_bit (g m c : ℕ) :
    (act g m).testBit c = true ↔ ∃ i < 13, m.testBit i = true ∧ dig g i = c := by
  have key : ∀ l : List ℕ, (Nat.testBit (List.rec 0 (fun i _ ih =>
      pick (bit m i) (Nat.lor (one (dig g i)) ih) ih) l : ℕ) c = true) ↔
        ∃ i ∈ l, m.testBit i = true ∧ dig g i = c := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      change Nat.testBit (pick (bit m i) (one (dig g i) ||| _) _) c = true ↔ _
      rw [pick_eq, bit_eq]
      split_ifs with h
      · rw [Nat.testBit_or, Bool.or_eq_true, ih, one_bit]
        simp [h]
      · rw [ih]; simp [h]
  rw [act, key]
  simp only [mem_thirteen]

theorem D_act (g m : ℕ) (σ : Equiv.Perm (Fin 13)) (h : ∀ i : Fin 13, (σ i : ℕ) = dig g i) :
    D (act g m) = mv σ (D m) := by
  ext x
  rw [mem_D, act_bit, mem_mv, mem_D]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    have : σ ⟨i, hi⟩ = x := Fin.ext (by rw [h]; exact h2)
    rw [← this]; simpa using h1
  · intro hx
    exact ⟨σ.symm x, (σ.symm x).isLt, hx, by rw [← h]; simp⟩

def Pres (𝒯 : List (Finset Block)) (σ : Equiv.Perm (Fin 13)) : Prop :=
  σ 0 = 0 ∧ ∀ T ∈ 𝒯, T.image (mv σ) = T

theorem Pres.symm {𝒯 : List (Finset Block)} {σ : Equiv.Perm (Fin 13)} (h : Pres 𝒯 σ) :
    Pres 𝒯 σ.symm := by
  refine ⟨by rw [Equiv.symm_apply_eq, h.1], fun T hT => ?_⟩
  conv_lhs => rw [← h.2 T hT, image_image]
  rw [show mv σ.symm ∘ mv σ = id from funext fun b => mv_symm' σ b, image_id]

theorem Pres.trans {𝒯 : List (Finset Block)} {σ τ : Equiv.Perm (Fin 13)} (h : Pres 𝒯 σ)
    (h' : Pres 𝒯 τ) : Pres 𝒯 (σ.trans τ) := by
  refine ⟨by rw [Equiv.trans_apply, h.1, h'.1], fun T hT => ?_⟩
  conv_rhs => rw [← h'.2 T hT, ← h.2 T hT, image_image]
  congr 1
  funext b; ext x; simp [mem_mv]

theorem Pres.refl (𝒯 : List (Finset Block)) : Pres 𝒯 (Equiv.refl _) := by
  refine ⟨rfl, fun T _ => ?_⟩
  rw [show mv (Equiv.refl _) = id from funext fun b => by ext x; simp [mem_mv], image_id]

/-- The blocks of the pool fall into the orbits `parts`. It is enough to add the first block of an
orbit, when no block of the earlier orbits occurs. -/
theorem sym_step (gens P pool : List ℕ) (parts : List (List ℕ)) (hlen : P.length < 9)
    (hg : ∀ g ∈ gens, ∃ σ : Equiv.Perm (Fin 13), (∀ i, (σ i : ℕ) = dig g i) ∧ σ 0 = 0)
    (hP : ∀ g ∈ gens, ∀ m ∈ P, act g m ∈ P)
    (hO : ∀ O ∈ parts, ∀ g ∈ gens, ∀ m ∈ O, act g m ∈ O)
    (hr : ∀ O ∈ parts, ∃ x, ∀ R : ℕ → Prop, R x → (∀ g ∈ gens, ∀ y, R y → R (act g y)) →
      ∀ y ∈ O, R y)
    (hpool : ∀ m ∈ pool, ∃ O ∈ parts, m ∈ O)
    (h : ∀ A h t B, parts = A ++ (h :: t) :: B → StateOK κ (P ++ [h]) ((h :: t) :: B).flatten) :
    StateOK κ P pool := by
  classical
  intro F hF hPF hFP
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯, 𝒯 = famD P :: parts.map famD := ⟨_, rfl⟩
  have hclosed : ∀ (l : List ℕ) (g : ℕ) (σ : Equiv.Perm (Fin 13)), (∀ i, (σ i : ℕ) = dig g i) →
      (∀ m ∈ l, act g m ∈ l) → (famD l).image (mv σ) = famD l := by
    intro l g σ hσ hl
    apply eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
      clear hb
      rename' hb' => hb
      obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp hb
      exact (mem_famD _ _).mpr ⟨_, hl m hm, D_act g m σ hσ⟩
    · rw [card_image_of_injective _ (mv_inj σ)]
  have hpres : ∀ g ∈ gens, ∃ σ, Pres 𝒯 σ ∧ ∀ i, (σ i : ℕ) = dig g i := by
    intro g hgg
    obtain ⟨σ, h1, h2⟩ := hg g hgg
    refine ⟨σ, ⟨h2, fun T hT => ?_⟩, h1⟩
    rw [h𝒯] at hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact hclosed P g σ h1 (hP g hgg)
    · obtain ⟨O, hO1, rfl⟩ := List.mem_map.mp hT
      exact hclosed O g σ h1 (hO O hO1 g hgg)
  have htrans : ∀ O ∈ parts, ∀ y ∈ O, ∀ z ∈ O, ∃ σ, Pres 𝒯 σ ∧ mv σ (D y) = D z := by
    intro O hO1 y hy z hz
    obtain ⟨x, hx⟩ := hr O hO1
    have h1 := hx (fun y => ∃ σ, Pres 𝒯 σ ∧ mv σ (D x) = D y)
      ⟨Equiv.refl _, Pres.refl _, by ext i; simp [mem_mv]⟩ (by
        rintro g hgg y ⟨σ, k1, k2⟩
        obtain ⟨τ, k3, k4⟩ := hpres g hgg
        refine ⟨σ.trans τ, k1.trans k3, ?_⟩
        rw [D_act g y τ k4, ← k2]; ext i; simp [mem_mv])
    obtain ⟨σ, k1, k2⟩ := h1 y hy
    obtain ⟨τ, k3, k4⟩ := h1 z hz
    refine ⟨σ.symm.trans τ, k1.symm.trans k3, ?_⟩
    rw [← k4, ← k2]; ext i; simp [mem_mv]
  -- the first orbit which occurs
  let occ : List ℕ → Prop := fun O => ∃ y ∈ O, D y ∈ F ∧ D y ∉ famD P
  have hex : ∃ O ∈ parts, occ O := by
    by_contra hn
    have : F ⊆ famD P := by
      intro b hb
      rcases mem_union.mp (hFP hb) with h1 | h1
      · exact h1
      · by_contra hbP
        obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp h1
        obtain ⟨O, hO1, hmO⟩ := hpool m hm
        exact hn ⟨O, hO1, m, hmO, hb, hbP⟩
    have h1 := card_le_card this
    have h2 : #(famD P) ≤ P.length := le_trans (List.toFinset_card_le _) (by rw [List.length_map])
    have := hF.lo
    omega
  have hfirst : ∀ parts : List (List ℕ), (∃ O ∈ parts, occ O) →
      ∃ A O B, parts = A ++ O :: B ∧ occ O ∧ ∀ O' ∈ A, ¬ occ O' := by
    intro parts
    induction parts with
    | nil => rintro ⟨O, hO, -⟩; cases hO
    | cons O parts ih =>
      intro hx
      by_cases ho : occ O
      · exact ⟨[], O, parts, rfl, ho, by simp⟩
      · obtain ⟨A, O', B, h1, h2, h3⟩ := ih (by
          obtain ⟨O', h1, h2⟩ := hx
          rcases List.mem_cons.mp h1 with rfl | h1
          · exact absurd h2 ho
          · exact ⟨O', h1, h2⟩)
        refine ⟨O :: A, O', B, by rw [h1]; rfl, h2, fun O'' hO'' => ?_⟩
        rcases List.mem_cons.mp hO'' with rfl | hO''
        · exact ho
        · exact h3 O'' hO''
  obtain ⟨A, O, B, hparts, ⟨y, hyO, hyF, hyP⟩, hA⟩ := hfirst parts hex
  obtain ⟨x, t, rfl⟩ : ∃ x t, O = x :: t := by
    cases O with
    | nil => cases hyO
    | cons x t => exact ⟨x, t, rfl⟩
  have hOp : (x :: t) ∈ parts := by rw [hparts]; simp
  obtain ⟨σ, hσ, hxy⟩ := htrans _ hOp y hyO x List.mem_cons_self
  have hstate := h A x t B hparts (F.image (mv σ)) (hF.mv σ hσ.1) ?_ ?_
  · have := hstate.mv σ.symm
    rwa [image_image, show mv σ.symm ∘ mv σ = id from funext fun b => mv_symm' σ b, image_id] at this
  · intro b hb
    obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp hb
    rcases List.mem_append.mp hm with hm | hm
    · have h1 : D m ∈ famD P := (mem_famD _ _).mpr ⟨m, hm, rfl⟩
      rw [← hσ.2 (famD P) (by rw [h𝒯]; exact List.mem_cons_self)] at h1
      exact image_subset_image hPF h1
    · rw [List.mem_singleton] at hm
      subst hm
      exact mem_image.mpr ⟨_, hyF, hxy⟩
  · intro b hb
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hb
    clear hb
    rename' hb' => hb
    have hin : ∀ T ∈ 𝒯, b ∈ T → mv σ b ∈ T := fun T hT hbT => by
      rw [← hσ.2 T hT]; exact mem_image_of_mem _ hbT
    by_cases hbP : b ∈ famD P
    · have := hin (famD P) (by rw [h𝒯]; exact List.mem_cons_self) hbP
      obtain ⟨m, hm, h1⟩ := (mem_famD _ _).mp this
      exact mem_union_left _ ((mem_famD _ _).mpr ⟨m, List.mem_append_left _ hm, h1⟩)
    · have hb2 := (mem_union.mp (hFP hb)).resolve_left hbP
      obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp hb2
      obtain ⟨O', hO', hmO'⟩ := hpool m hm
      have hO2 : O' ∈ (x :: t) :: B := by
        rw [hparts] at hO'
        rcases List.mem_append.mp hO' with h1 | h1
        · exact absurd ⟨m, hmO', hb, hbP⟩ (hA O' h1)
        · exact h1
      have := hin (famD O') (by rw [h𝒯]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hO'))
        ((mem_famD _ _).mpr ⟨m, hmO', rfl⟩)
      obtain ⟨n, hn, h1⟩ := (mem_famD _ _).mp this
      exact mem_union_right _ ((mem_famD _ _).mpr ⟨n, List.mem_flatten.mpr ⟨O', hO2, hn⟩, h1⟩)

/- #### Orbits -/

def stepG {β : Type} (gens : List Nat) (y : Nat) (k : Nat → List Nat → β) : Nat → List Nat → β :=
  List.rec (fun seen todo => k seen todo) (fun g _ ih seen todo => force (act g y) fun z =>
    pick (bit seen z) (ih seen todo) (force (Nat.lor seen (one z)) fun s => ih s (z :: todo))) gens

def orb (gens : List Nat) (n : Nat) : List Nat → Nat → List Nat → List Nat :=
  Nat.rec (fun _ _ acc => acc) (fun _ ih todo seen acc => List.rec acc (fun y rest _ =>
    stepG gens y (fun seen todo => ih todo seen (y :: acc)) seen rest) todo) n

theorem orb_spec (gens : List ℕ) (R : ℕ → Prop) (hR : ∀ g ∈ gens, ∀ y, R y → R (act g y)) (n : ℕ)
    (todo : List ℕ) (seen : ℕ) (acc : List ℕ) (h1 : ∀ y ∈ todo, R y) (h2 : ∀ y ∈ acc, R y) :
    ∀ y ∈ orb gens n todo seen acc, R y := by
  induction n generalizing todo seen acc with
  | zero => exact h2
  | succ n ih =>
    cases todo with
    | nil => exact h2
    | cons y rest =>
      have hy := h1 y List.mem_cons_self
      change ∀ z ∈ stepG gens y (fun seen todo => orb gens n todo seen (y :: acc)) seen rest, R z
      have key : ∀ (gs : List ℕ), (∀ g ∈ gs, g ∈ gens) → ∀ seen todo, (∀ y ∈ todo, R y) →
          ∀ z ∈ stepG gs y (fun seen todo => orb gens n todo seen (y :: acc)) seen todo, R z := by
        intro gs
        induction gs with
        | nil =>
          intro _ seen todo ht
          exact ih todo seen (y :: acc) ht (by
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hy
            · exact h2 z hz)
        | cons g gs ihg =>
          intro hgs seen todo ht
          have hgs' : ∀ g ∈ gs, g ∈ gens := fun a ha => hgs a (List.mem_cons_of_mem _ ha)
          change ∀ z ∈ pick (bit seen (act g y)) (stepG gs y _ seen todo)
            (stepG gs y _ (Nat.lor seen (one (act g y))) (act g y :: todo)), R z
          rw [pick_eq]
          split_ifs
          · exact ihg hgs' seen todo ht
          · refine ihg hgs' _ _ ?_
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact hR g (hgs g List.mem_cons_self) y hy
            · exact ht z hz
      exact key gens (fun _ h => h) seen rest fun z hz => h1 z (List.mem_cons_of_mem _ hz)

def bits (l : List Nat) : Nat := List.rec 0 (fun a _ ih => Nat.lor (one a) ih) l

theorem bits_iff (l : List ℕ) (m : ℕ) : bit (bits l) m = true ↔ m ∈ l := by
  rw [bit_eq]
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    change (one a ||| bits l).testBit m = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, one_bit, List.mem_cons, decide_eq_true_eq]
    exact or_congr_left eq_comm

def sieve (f : Nat → Bool) (l : List Nat) : List Nat :=
  List.rec [] (fun a _ ih => pick (f a) (a :: ih) ih) l

theorem sieve_eq (f : Nat → Bool) (l : List Nat) : sieve f l = l.filter f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change pick (f a) (a :: sieve f l) (sieve f l) = _
    rw [pick_eq, ih, List.filter_cons]

def forceL {β : Type} (l : List Nat) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => ih fun as => k (a :: as)) l

theorem forceL_eq {β : Type} (l : List Nat) (k : List Nat → β) : forceL l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih => change forceL as (fun as => k (a :: as)) = _; rw [ih]

def mkParts (gens : List Nat) (n : Nat) : List Nat → List (List Nat) :=
  Nat.rec (fun _ => []) (fun _ ih pool => List.rec [] (fun x _ _ =>
    forceL (orb gens 600 [x] (one x) []) fun O => force (bits O) fun b => O ::
      forceL (sieve (fun m => pick (bit b m) false true) pool) ih) pool) n

/-- The orbits; without symmetries every block is an orbit. -/
def orbits (gens pool : List Nat) : List (List Nat) :=
  List.rec (List.rec [] (fun a _ ih => [a] :: ih) pool) (fun _ _ _ => mkParts gens 600 pool) gens

theorem orbits_spec (gens pool : List ℕ) : ∀ O ∈ orbits gens pool, ∃ x, ∀ R : ℕ → Prop, R x →
    (∀ g ∈ gens, ∀ y, R y → R (act g y)) → ∀ y ∈ O, R y := by
  cases gens with
  | nil =>
    change ∀ O ∈ (List.rec [] (fun a _ ih => [a] :: ih) pool : List (List ℕ)), _
    induction pool with
    | nil => intro O hO; cases hO
    | cons a l ih =>
      intro O hO
      rcases List.mem_cons.mp hO with rfl | hO
      · exact ⟨a, fun R h _ y hy => by rw [List.mem_singleton] at hy; rwa [hy]⟩
      · exact ih O hO
  | cons g gs =>
    change ∀ O ∈ mkParts (g :: gs) 600 pool, _
    generalize g :: gs = gens
    generalize 600 = n
    induction n generalizing pool with
    | zero => intro O hO; cases hO
    | succ n ih =>
      cases pool with
      | nil => intro O hO; cases hO
      | cons x l =>
        change ∀ O ∈ forceL (orb gens 600 [x] (one x) []) (fun O => O ::
          forceL (sieve (fun m => pick (bit (bits O) m) false true) (x :: l)) (mkParts gens n)), _
        rw [forceL_eq, forceL_eq]
        intro O hO
        rcases List.mem_cons.mp hO with rfl | hO
        · exact ⟨x, fun R h1 h2 => orb_spec gens R h2 600 [x] _ [] (by simpa using h1) (by simp)⟩
        · exact ih _ O hO

/-- The conditions of `sym_step`. -/
def symOK (gens P pool : List Nat) (parts : List (List Nat)) : Bool :=
  pick (Nat.ble (count (fun _ => true) P) 8)
    (pick (every (fun g => pick (isPerm g) (pick (Nat.beq (dig g 0) 0)
      (every (fun m => some' (Nat.beq (act g m)) P) P) false) false) gens)
    (pick (every (fun O => force (bits O) fun b =>
      every (fun g => every (fun m => bit b (act g m)) O) gens) parts)
      (force (List.rec 0 (fun O _ ih => Nat.lor (bits O) ih) parts) fun b => every (bit b) pool)
      false) false) false

theorem symOK_spec (gens P pool : List ℕ) (h : symOK gens P pool (orbits gens pool) = true)
    (hc : ∀ A h t B, orbits gens pool = A ++ (h :: t) :: B →
      StateOK κ (P ++ [h]) ((h :: t) :: B).flatten) : StateOK κ P pool := by
  have hr := orbits_spec gens pool
  generalize orbits gens pool = parts at *
  rw [symOK, pick_eq] at h
  split_ifs at h with h0
  rw [pick_eq] at h
  split_ifs at h with h1
  rw [pick_eq] at h
  split_ifs at h with h2
  rw [every_iff] at h1 h2
  refine sym_step gens P pool parts ?_ ?_ ?_ ?_ hr ?_ hc
  · have := Nat.le_of_ble_eq_true h0
    rw [count_eq, List.filter_true] at this; omega
  · intro g hg
    have := h1 g hg
    rw [pick_eq] at this
    split_ifs at this with k1
    rw [pick_eq] at this
    split_ifs at this with k2
    obtain ⟨σ, hσ⟩ := isPerm_spec g k1
    exact ⟨σ, hσ, Fin.ext (by rw [hσ]; exact (beq_iff _ _).mp k2)⟩
  · intro g hg m hm
    have := h1 g hg
    rw [pick_eq] at this
    split_ifs at this with k1
    rw [pick_eq] at this
    split_ifs at this with k2
    obtain ⟨n, hn, h3⟩ := (some_iff _ _).mp ((every_iff _ _).mp this m hm)
    rw [(beq_iff _ _).mp h3]; exact hn
  · intro O hO g hg m hm
    have h3 : every (fun g => every (fun m => bit (bits O) (act g m)) O) gens = true := h2 O hO
    exact (bits_iff _ _).mp ((every_iff _ _).mp ((every_iff _ _).mp h3 g hg) m hm)
  · intro m hm
    have h3 : bit (List.rec 0 (fun O _ ih => Nat.lor (bits O) ih) parts : ℕ) m = true :=
      (every_iff _ _).mp h m hm
    rw [bit_eq] at h3
    clear h hc h2 hr
    induction parts with
    | nil => simp at h3
    | cons O parts ih =>
      change (bits O ||| (List.rec 0 (fun O _ ih => Nat.lor (bits O) ih) parts : ℕ)).testBit m = true at h3
      rw [Nat.testBit_or, Bool.or_eq_true] at h3
      rcases h3 with h3 | h3
      · exact ⟨O, List.mem_cons_self, (bits_iff _ _).mp (by rw [bit_eq]; exact h3)⟩
      · obtain ⟨O', h4, h5⟩ := ih h3
        exact ⟨O', List.mem_cons_of_mem _ h4, h5⟩

/- #### Smaller pools -/

theorem atl_card (k x : ℕ) (hx : x < 2^13) (h : atl k x = true) : k ≤ #(D x) := by
  have key : ∀ k x, atl k x = true → ∃ R : Finset ℕ, #R = k ∧ ∀ j ∈ R, x.testBit j = true := by
    intro k
    induction k with
    | zero => intro x _; exact ⟨∅, rfl, by simp⟩
    | succ k ih =>
      intro x h
      change pick (Nat.beq x 0) false (atl k (drop x (lgB x))) = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      have h0 : x ≠ 0 := fun hv => h0 ((beq_iff _ _).mpr hv)
      obtain ⟨R, h1, h2⟩ := ih _ h
      have hd := drop_bit x _ (lgB_bit x h0)
      refine ⟨insert (lgB x) R, ?_, ?_⟩
      · rw [card_insert_of_notMem, h1]
        intro hn
        have := h2 _ hn
        rw [hd] at this; simp at this
      · intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact lgB_bit x h0
        · have := h2 j hj
          rw [hd, Bool.and_eq_true] at this
          exact this.1
  obtain ⟨R, h1, h2⟩ := key k x h
  rw [← h1]
  have hR : ∀ j ∈ R, j < 13 := by
    intro j hj
    by_contra hn
    have := h2 j hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (not_lt.mp hn)))] at this
    cases this
  refine card_le_card_of_injOn (fun j => if h : j < 13 then (⟨j, h⟩ : Fin 13) else 0) ?_ ?_
  · intro j hj
    have := hR j hj
    simp only [dif_pos this]
    exact mem_coe.mpr ((mem_D _ _).mpr (h2 j hj))
  · intro a ha b hb hab
    simp only [dif_pos (hR a ha), dif_pos (hR b hb)] at hab
    exact congrArg Fin.val hab

def full (P : List Nat) : Nat := pick (nd P)
  (bits (sieve (fun i => Nat.ble 5 (count (fun m => bit m i) P)) thirteen)) 0

def quads (P : List Nat) : Bool := pick (nd P) (Nat.ble 2 (count (atl 4) P)) false

/-- Can `m` be added to the blocks `h :: P`, where the points in `u` are full? -/
def fits (h u : Nat) (q : Bool) (m : Nat) : Bool :=
  pick (atl 2 (Nat.land m h)) false (pick (Nat.beq (Nat.land m u) 0) (pick q
    (pick (atl 4 (Nat.land m 8191)) false true) true) false)

def small (l : List Nat) : Bool := every (fun m => Nat.ble (Nat.add m 1) 8192) l

theorem small_spec {l : List ℕ} (h : small l = true) : ∀ a ∈ l, a < 2^13 := by
  intro a ha
  have := Nat.le_of_ble_eq_true ((every_iff _ _).mp h a ha)
  change a + 1 ≤ 8192 at this
  omega

theorem in_P {F : Finset Block} {P : List ℕ} (hP : famD P ⊆ F) (hn : P.Nodup)
    (hl : ∀ a ∈ P, a < 2^13) (Q : Block → Prop) [DecidablePred Q] (f : ℕ → Bool)
    (hf : ∀ m ∈ P, f m = true → Q (D m)) (h : #(F.filter Q) ≤ count f P) (b : Block) (hb : b ∈ F)
    (hQ : Q b) : b ∈ famD P := by
  have h1 := card_famD hn hl Q f hf
  have h2 : (famD P).filter Q = F.filter Q :=
    eq_of_subset_of_card_le (filter_subset_filter _ hP) (le_trans h h1)
  have : b ∈ F.filter Q := mem_filter.mpr ⟨hb, hQ⟩
  rw [← h2] at this
  exact (mem_filter.mp this).1

theorem fits_spec (P pool : List ℕ) (h : ℕ) (hs : small (h :: P) = true)
    (hok : StateOK κ (P ++ [h]) (sieve (fits h (full (h :: P)) (quads (h :: P))) pool)) :
    StateOK κ (P ++ [h]) pool := by
  intro F hF h1 h2
  refine hok F hF h1 fun b hb => ?_
  have hsm := small_spec hs
  have hfe : famD (h :: P) = famD (P ++ [h]) := by
    ext b; rw [mem_famD, mem_famD]; simp [or_comm]
  have h1' : famD (h :: P) ⊆ F := by rw [hfe]; exact h1
  by_cases hbP : b ∈ famD (P ++ [h])
  · exact mem_union_left _ hbP
  · obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp ((mem_union.mp (h2 hb)).resolve_left hbP)
    refine mem_union_right _ ((mem_famD _ _).mpr ⟨m, ?_, rfl⟩)
    rw [sieve_eq, List.mem_filter]
    refine ⟨hm, ?_⟩
    have c1 : ¬ atl 2 (Nat.land m h) = true := by
      intro hn
      have h3 := atl_card 2 _ (lt_of_le_of_lt Nat.and_le_right (hsm h List.mem_cons_self)) hn
      have h4 : D (Nat.land m h) = D m ∩ D h := by
        ext i
        rw [mem_inter, mem_D, mem_D, mem_D]
        change (m &&& h).testBit i = true ↔ _
        rw [Nat.testBit_and, Bool.and_eq_true]
      change 2 ≤ #(D (Nat.land m h)) at h3
      rw [h4] at h3
      have := hF.lin (D m) hb (D h) (h1 ((mem_famD _ _).mpr ⟨h, by simp, rfl⟩)) (by
        rintro h5
        exact hbP (by rw [h5]; exact (mem_famD _ _).mpr ⟨h, by simp, rfl⟩))
      omega
    have c2 : Nat.beq (Nat.land m (full (h :: P))) 0 = true := by
      rw [beq_iff]
      change m &&& full (h :: P) = 0
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit, Nat.testBit_and]
      by_contra hn
      rw [Bool.not_eq_false, Bool.and_eq_true] at hn
      obtain ⟨n1, n2⟩ := hn
      rw [full, pick_eq] at n2
      split_ifs at n2 with n3
      · rw [← bit_eq, bits_iff, sieve_eq, List.mem_filter, mem_thirteen] at n2
        refine hbP (hfe ▸ in_P h1' (nd_spec _ n3) hsm (fun b => (⟨i, n2.1⟩ : Fin 13) ∈ b)
          (fun m => bit m i) (fun a _ ha => (mem_D _ _).mpr (by rw [bit_eq] at ha; exact ha))
          (le_trans (hF.deg _) (Nat.le_of_ble_eq_true n2.2)) (D m) hb ((mem_D _ _).mpr n1))
      · simp at n2
    have c3 : quads (h :: P) = true → ¬ atl 4 (Nat.land m 8191) = true := by
      intro n1 n2
      rw [quads, pick_eq] at n1
      split_ifs at n1 with n3
      have key : ∀ m, m < 2^13 → D m ∈ F → atl 4 m = true → #(D m) = 4 := by
        intro m hm hmF h4
        have := atl_card 4 m hm h4
        rcases hF.size _ hmF with h5 | h5 <;> omega
      have hm4 : D (Nat.land m 8191) = D m := by
        ext i
        rw [mem_D, mem_D]
        change (m &&& (2^13-1)).testBit i = true ↔ _
        rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt, Bool.and_true]
      have hm4 : #(D m) = 4 := by
        rw [← hm4]
        exact key _ (lt_of_le_of_lt Nat.and_le_right (by decide)) (by rw [hm4]; exact hb) n2
      refine hbP (hfe ▸ in_P h1' (nd_spec _ n3) hsm (fun b => #b = 4) (atl 4)
        (fun a ha h4 => key a (hsm a ha) (h1' ((mem_famD _ _).mpr ⟨a, ha, rfl⟩)) h4)
        (by rw [hF.two]; exact Nat.le_of_ble_eq_true n1) (D m) hb hm4)
    rw [fits, pick_eq, if_neg c1, pick_eq, if_pos c2, pick_eq]
    split_ifs with h6
    · rw [pick_eq, if_neg (c3 h6)]
    · rfl

/- ### The last four blocks -/

def len (l : List Nat) : Nat := count (fun _ => true) l

theorem len_eq (l : List ℕ) : len l = l.length := by rw [len, count_eq, List.filter_true]

def maps (f : Nat → Nat) (l : List Nat) : List Nat := List.rec [] (fun a _ ih => f a :: ih) l

theorem maps_eq (f : ℕ → ℕ) (l : List ℕ) : maps f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => change f a :: maps f l = _; rw [ih]; rfl

def full1 (n : Nat) : Nat := Nat.sub (one n) 1

theorem full1_eq (n : ℕ) : full1 n = 2^n-1 := by
  change (1 <<< n) - 1 = _; rw [Nat.one_shiftLeft]

/-- The blocks of `l` as already placed, numbered from `n` on. -/
def placed (row : Nat → Nat) (FULL : Nat) (l : List Nat) : Nat → List Blk :=
  List.rec (fun _ => []) (fun _ _ ih n => ⟨n, Nat.land (row n) FULL⟩ :: ih (Nat.add n 1)) l

/-- The colorings of the first eight blocks. -/
def base (LM X0 : Nat) (QO : List Blk) : List Nat :=
  List.rec [X0] (fun b _ ih => ext LM b.i b.K ih) QO

theorem base_spec {S : ℕ → Block} {st : Finset Block} {W LM X0 : ℕ} (hLM : LMok W LM)
    (hX0 : Valid S st W X0 ∅) (Q : List Blk) (hQ : QOK S W Q) :
    Vs S st W (base LM X0 Q) (idx Q) := by
  induction Q with
  | nil =>
    intro X hX
    rw [show X = X0 from List.mem_singleton.mp hX]
    exact hX0
  | cons b Q ih =>
    rw [idx_cons]
    exact ext_spec hLM (hQ b List.mem_cons_self) _ _
      (ih fun a ha => hQ a (List.mem_cons_of_mem _ ha))

def goAt (labs : List (List Nat)) (st : List Nat) (W N FULL LM MT : Nat) (row : Nat → Nat)
    (QO : List Blk) (cs : List Nat) (a : Nat) : Bool :=
  force (Nat.land (row a) FULL) fun K =>
    node4 W FULL LM row (fun l => big (st ++ maps (get 13 8191 MT) l))
      (fun l => chk labs (st ++ maps (get 13 8191 MT) l)) (⟨a, K⟩ :: QO)
      (Nat.land (Nat.shiftRight (row a) W) (Nat.xor (full1 N) (full1 (Nat.add a 1))))
      (ext LM a K cs)

def goLoop (f : Nat → Bool) (parts : List (List Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun O _ ih a => List.rec (ih a)
    (fun _ _ _ => pick (f a) (force (Nat.add a (len O)) ih) false) O) parts

def flat (parts : List (List Nat)) : List Nat := List.rec [] (fun O _ ih => O ++ ih) parts

theorem flat_eq (parts : List (List ℕ)) : flat parts = parts.flatten := by
  induction parts with
  | nil => rfl
  | cons O parts ih => change O ++ flat parts = _; rw [ih]; rfl

def laneMask (W : Nat) : Nat := List.rec 0 (fun l _ ih => Nat.lor (one l) ih) (shifts W)

def rowTab (U : List Nat) (W : Nat) (Hs : List Nat) : Nat :=
  pack (Nat.mul 2 W) (maps (fun m => rowLoop (full1 W) W Hs m 0 0) U)

def firstLanes (st : List Nat) (W : Nat) (Hs : List Nat) : Nat :=
  pack W (maps (fun s => Nat.xor (full1 W) (Nat.land (rowLoop (full1 W) W Hs s 0 0) (full1 W))) st ++
    [full1 W])

def go (labs : List (List Nat)) (P : List Nat) (parts : List (List Nat)) : Bool :=
  forceL (List.take 5 P) fun st => forceL (List.drop 5 P) fun O5 => forceL (flat parts) fun fl =>
  forceL (fl ++ O5) fun U => force (len U) fun W => forceL (maps (has U) thirteen) fun Hs =>
  force (rowTab U W Hs) fun TAB => force (pack 13 U) fun MT =>
  force (firstLanes st W Hs) fun X0 =>
  pick (pick (Nat.beq (len P) 8) (pick (pick (small U) (small P) false) (pick (nd P)
    (force (bits P) fun b => every (fun m => pick (bit b m) false true) fl) false) false) false)
    ((fun QO => goLoop (goAt labs st W (len fl) (full1 W) (laneMask W) MT
      (get (Nat.mul 2 W) (full1 (Nat.mul 2 W)) TAB) QO (base (laneMask W) X0 QO)) parts 0)
      (placed (get (Nat.mul 2 W) (full1 (Nat.mul 2 W)) TAB) (full1 W) O5 (len fl))) false

theorem goLoop_spec (f : ℕ → Bool) (parts : List (List ℕ)) (a : ℕ) (h : goLoop f parts a = true)
    (A : List (List ℕ)) (x : ℕ) (t : List ℕ) (B : List (List ℕ)) (hp : parts = A ++ (x :: t) :: B) :
    f (a + A.flatten.length) = true := by
  induction A generalizing parts a with
  | nil =>
    subst hp
    change pick (f a) (goLoop f B (a + len (x :: t))) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    simpa using h0
  | cons O A ih =>
    subst hp
    cases O with
    | nil =>
      change goLoop f (A ++ (x :: t) :: B) a = true at h
      simpa using ih _ a h rfl
    | cons y s =>
      change pick (f a) (goLoop f (A ++ (x :: t) :: B) (a + len (y :: s))) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      have := ih _ _ h rfl
      rw [len_eq] at this
      rwa [List.flatten_cons, List.length_append, ← add_assoc]

theorem laneMask_ok (W : ℕ) : LMok W (laneMask W) := by
  intro c hc
  rw [laneMask] at hc
  generalize shifts W = l at *
  induction l with
  | nil => simp at hc
  | cons a l ih =>
    change (one a ||| (List.rec 0 (fun l _ ih => Nat.lor (one l) ih) l : ℕ)).testBit c = true at hc
    rw [Nat.testBit_or, Bool.or_eq_true, one_bit, decide_eq_true_eq] at hc
    rcases hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hc)

theorem laneMask_ok' (W : ℕ) : ∀ c ∈ shifts W, (laneMask W).testBit c = true := by
  intro c hc
  rw [laneMask]
  generalize shifts W = l at *
  induction l with
  | nil => cases hc
  | cons a l ih =>
    change (one a ||| (List.rec 0 (fun l _ ih => Nat.lor (one l) ih) l : ℕ)).testBit c = true
    rw [Nat.testBit_or, one_bit, Bool.or_eq_true]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Or.inl (decide_eq_true rfl)
    · exact Or.inr (ih hc)

theorem placed_spec (S : ℕ → Block) (W FULL : ℕ) (row : ℕ → ℕ) (h1 : RowK S W FULL row) (l : List ℕ)
    (n : ℕ) (hn : n + l.length ≤ W) : QOK S W (placed row FULL l n) ∧
      ∀ i, i ∈ idx (placed row FULL l n) ↔ n ≤ i ∧ i < n + l.length := by
  induction l generalizing n with
  | nil => exact ⟨(by intro b hb; cases hb), fun i => ⟨(by intro h; cases h), fun h => by simp at h; omega⟩⟩
  | cons a l ih =>
    rw [List.length_cons] at hn
    obtain ⟨i1, i2⟩ := ih (n+1) (by omega)
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h1 n (by omega)
      · exact i1 b hb
    · intro i
      change i ∈ idx (⟨n, _⟩ :: placed row FULL l (n+1)) ↔ _
      rw [idx_cons, mem_insert, i2, List.length_cons]
      dsimp only
      omega

theorem firstLanes_ok (U st : List ℕ) (hst : st.length ≤ 5) (hW0 : 0 < U.length) :
    Valid (Sof U) (famD st) U.length (firstLanes st U.length (maps (has U) thirteen)) ∅ := by
  classical
  set W := U.length with hWdef
  have hfam : fam (Sof U) (famD st) ∅ = famD st := by simp [fam]
  have hfull := full1_eq W
  have hlt : ∀ a ∈ maps (fun s => Nat.xor (full1 W) (Nat.land (rowLoop (full1 W) W
      (maps (has U) thirteen) s 0 0) (full1 W))) st ++ [full1 W], a < 2^W := by
    have h0 : full1 W < 2^W := by rw [hfull]; have := Nat.two_pow_pos W; omega
    intro a ha
    rw [maps_eq] at ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.xor_lt_two_pow h0 (lt_of_le_of_lt Nat.and_le_right h0)
    · rw [List.mem_singleton] at ha; rw [ha]; exact h0
  refine ⟨fun b => W * (st.map D).idxOf b, fun a ha => ?_⟩
  rw [hfam] at ha
  have ham : a ∈ st.map D := List.mem_toFinset.mp ha
  have hk : (st.map D).idxOf a < st.length := by
    have := List.idxOf_lt_length_of_mem ham; rwa [List.length_map] at this
  refine ⟨?_, ?_, ?_⟩
  · have : ∀ k ≤ 5, W * k ∈ shifts W := by
      intro k hk
      change W * k ∈ [5*W, 4*W, 3*W, 2*W, W, 0]
      interval_cases k <;> simp [mul_comm]
    exact this _ (by omega)
  · intro b hb hne hm h
    rw [hfam] at hb
    have hbm : b ∈ st.map D := List.mem_toFinset.mp hb
    exact hne ((List.idxOf_inj ham).mp (Nat.eq_of_mul_eq_mul_left hW0 h))
  · intro j hj hx
    rw [firstLanes, pack_bit W _ hlt _ _ hj, maps_eq, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rwa [List.length_map]), List.getElem?_map,
      List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] at hx
    have hDa : D (st[(st.map D).idxOf a]) = a := by
      have := List.getElem_idxOf (List.idxOf_lt_length_of_mem ham)
      rwa [List.getElem_map] at this
    change ((full1 W) ^^^ (Nat.land _ (full1 W))).testBit j = true at hx
    rw [Nat.testBit_xor, hfull, Nat.testBit_two_pow_sub_one, decide_eq_true hj] at hx
    by_contra hd
    rw [← hDa] at hd
    have := (row_spec U (st[(st.map D).idxOf a])).2.1 j hj hd
    rw [maps_eq] at hx
    rw [this] at hx
    cases hx

theorem go_unfold (labs : List (List ℕ)) (P : List ℕ) (parts : List (List ℕ)) :
    go labs P parts = (fun fl U W Hs => pick (pick (Nat.beq P.length 8) (pick (pick (small U)
      (small P) false) (pick (nd P) (every (fun m => pick (bit (bits P) m) false true) fl) false)
        false) false) ((fun QO => goLoop (goAt labs (List.take 5 P) W fl.length (full1 W)
          (laneMask W) (pack 13 U) (get (Nat.mul 2 W) (full1 (Nat.mul 2 W)) (rowTab U W Hs)) QO
            (base (laneMask W) (firstLanes (List.take 5 P) W Hs) QO)) parts 0)
      (placed (get (Nat.mul 2 W) (full1 (Nat.mul 2 W)) (rowTab U W Hs)) (full1 W) (List.drop 5 P)
        fl.length)) false) parts.flatten (parts.flatten ++ List.drop 5 P)
          (parts.flatten ++ List.drop 5 P).length
            (maps (has (parts.flatten ++ List.drop 5 P)) thirteen) := by
  unfold go
  rw [forceL_eq, forceL_eq, forceL_eq, forceL_eq]
  unfold force
  beta_reduce
  rw [forceL_eq, flat_eq, len_eq, len_eq, len_eq]

theorem row_at (U : List ℕ) (W : ℕ) (hWe : W = U.length) (i : ℕ) (hi : i < W) :
    get (Nat.mul 2 W) (full1 (Nat.mul 2 W)) (rowTab U W (maps (has U) thirteen)) i =
      rowLoop (2^U.length-1) U.length (thirteen.map (has U)) (U.getD i 0) 0 0 := by
  rw [full1_eq, rowTab, get_pack, maps_eq, maps_eq, full1_eq, hWe, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (hWe ▸ hi), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (hWe ▸ hi), Option.map_some, Option.getD_some, Option.getD_some]
  intro b hb
  rw [maps_eq, maps_eq, full1_eq] at hb
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hb
  rw [hWe]
  exact (row_spec U m).1

theorem mask_at (U : List ℕ) (hUs : ∀ a ∈ U, a < 2^13) (l : List ℕ) :
    maps (get 13 8191 (pack 13 U)) l = l.map fun i => U.getD i 0 := by
  rw [maps_eq]
  exact List.map_congr_left fun i _ => get_pack 13 U hUs i

theorem Sof_append_left (U V : List ℕ) (i : ℕ) (h : i < U.length) :
    (U ++ V).getD i 0 = U.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, List.getD_eq_getElem?_getD]

theorem go_spec (labs : List (List ℕ)) (P : List ℕ) (parts : List (List ℕ))
    (h : go labs P parts = true) (A : List (List ℕ)) (x : ℕ) (t : List ℕ) (B : List (List ℕ))
    (hp : parts = A ++ (x :: t) :: B) : StateOK κ (P ++ [x]) ((x :: t) :: B).flatten := by
  classical
  rw [go_unfold] at h
  dsimp only at h
  obtain ⟨fl, hfl⟩ : ∃ fl, fl = parts.flatten := ⟨_, rfl⟩
  obtain ⟨O5, hO5⟩ : ∃ l, l = List.drop 5 P := ⟨_, rfl⟩
  obtain ⟨st, hst⟩ : ∃ l, l = List.take 5 P := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = fl ++ O5 := ⟨_, rfl⟩
  rw [← hfl, ← hO5, ← hst, ← hU] at h
  rw [pick_eq] at h
  split_ifs at h with hc
  rw [pick_eq] at hc
  split_ifs at hc with c1
  rw [pick_eq] at hc
  split_ifs at hc with c2
  rw [pick_eq] at hc c2
  split_ifs at hc with c3
  split_ifs at c2 with c4
  have hP8 : P.length = 8 := (beq_iff _ _).mp c1
  have hUs := small_spec c4
  have hPs := small_spec c2
  have hnP := nd_spec _ c3
  have hdis : ∀ m ∈ fl, m ∉ P := by
    intro m hm hmP
    have := (every_iff _ _).mp hc m hm
    rw [(bits_iff _ _).mpr hmP] at this
    cases this
  have hsplit : fl = A.flatten ++ ((x :: t) :: B).flatten := by rw [hfl, hp, List.flatten_append]
  have hUl : U.length = fl.length + O5.length := by rw [hU, List.length_append]
  have hOl : O5.length = 3 := by rw [hO5, List.length_drop, hP8]
  have hstl : st.length = 5 := by rw [hst, List.length_take, hP8]; rfl
  have hPe : P = st ++ O5 := by rw [hst, hO5, List.take_append_drop]
  have hxf : x ∈ fl := by rw [hsplit]; simp
  obtain ⟨W, hWe⟩ : ∃ W, W = U.length := ⟨_, rfl⟩
  have hW : 0 < W := by omega
  obtain ⟨a, ha⟩ : ∃ a, a = A.flatten.length := ⟨_, rfl⟩
  have haN : a < fl.length := by rw [hsplit, ha]; simp
  have hUa : U.getD a 0 = x := by
    rw [hU, Sof_append_left _ _ _ haN, hsplit, ha, List.getD_eq_getElem?_getD,
      List.getElem?_append_right le_rfl]
    simp
  obtain ⟨S, hS⟩ : ∃ S, S = Sof U := ⟨_, rfl⟩
  have hfull := full1_eq W
  -- the table
  obtain ⟨row, hrow⟩ : ∃ row, row = get (Nat.mul 2 W) (full1 (Nat.mul 2 W))
    (rowTab U W (maps (has U) thirteen)) := ⟨_, rfl⟩
  have hrowi : ∀ i < W, row i = rowLoop (2^U.length-1) U.length (thirteen.map (has U)) (U.getD i 0) 0 0 := by
    intro i hi
    rw [hrow]; exact row_at U W hWe i hi
  have h1 : RowK S W (full1 W) row := by
    intro i hi
    refine ⟨hi, fun j hj hd => ?_⟩
    rw [hrowi i hi, hfull]
    rw [hS] at hd
    have := (row_spec U (U.getD i 0)).2.1 j (hWe ▸ hj) hd
    rwa [← hWe] at this ⊢
  have h2 : RowC S W row := by
    intro i hi j hj hcd
    rw [hrowi i hi]
    rw [hS] at hcd
    have := (row_spec U (U.getD i 0)).2.2 j (hWe ▸ hj) hcd
    rwa [← hWe] at this ⊢
  have hmask : ∀ l : List ℕ, maps (get 13 8191 (pack 13 U)) l = l.map fun i => U.getD i 0 := by
    exact mask_at U hUs
  have hfamS : ∀ l : List ℕ, famD (st ++ l.map fun i => U.getD i 0) = fam S (famD st) l.toFinset := by
    intro l
    ext b
    rw [mem_famD, fam, mem_union, mem_famD, mem_image, hS]
    constructor
    · rintro ⟨m, hm, rfl⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact Or.inl ⟨m, hm, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
        exact Or.inr ⟨i, List.mem_toFinset.mpr hi, rfl⟩
    · rintro (⟨m, hm, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨m, List.mem_append_left _ hm, rfl⟩
      · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_toFinset.mp hi, rfl⟩), rfl⟩
  have hsm : ∀ l : List ℕ, (∀ i ∈ l, i < W) → ∀ m ∈ st ++ l.map (fun i => U.getD i 0), m < 2^13 := by
    intro l hl m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hPs m (by rw [hPe]; exact List.mem_append_left _ hm)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm
      have := hl i hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hWe ▸ this)]
      exact hUs _ (List.getElem_mem _)
  have hbig : BigOK S (famD st) W (fun l => big (st ++ maps (get 13 8191 (pack 13 U)) l)) := by
    intro l hl hb
    dsimp only at hb
    rw [hmask] at hb
    rw [← hfamS]
    exact big_spec _ (hsm l hl) hb
  have hchk : ChkOK S (famD st) W (fun l => chk labs (st ++ maps (get 13 8191 (pack 13 U)) l)) := by
    intro l hl hb
    dsimp only at hb
    rw [hmask] at hb
    rw [← hfamS]
    exact chk_spec labs _ (hsm l hl) hb
  -- the claim for the block number `a`
  obtain ⟨QO, hQO⟩ : ∃ QO, QO = placed row (full1 W) O5 fl.length := ⟨_, rfl⟩
  obtain ⟨q1, q2⟩ := placed_spec S W (full1 W) row h1 O5 fl.length (by omega)
  rw [← hQO] at q1 q2
  obtain ⟨X0, hX0e⟩ : ∃ X0, X0 = firstLanes st W (maps (has U) thirteen) := ⟨_, rfl⟩
  have hX0 : Valid S (famD st) W X0 ∅ := by
    rw [hX0e, hS, hWe]; exact firstLanes_ok U st hstl.le (by omega)
  have hga := goLoop_spec _ parts 0 h A x t B hp
  rw [← hWe, ← hrow, ← hQO, ← hX0e, Nat.zero_add, ← ha] at hga
  obtain ⟨Q, hQ⟩ : ∃ Q : List Blk, Q = ⟨a, Nat.land (row a) (full1 W)⟩ :: QO := ⟨_, rfl⟩
  have hQok : QOK S W Q := by
    intro b hb
    rw [hQ] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1 a (by omega)
    · exact q1 b hb
  obtain ⟨pl, hpl⟩ : ∃ pl, pl = Nat.land (Nat.shiftRight (row a) W) (Nat.xor (full1 fl.length)
    (full1 (Nat.add a 1))) := ⟨_, rfl⟩
  have hclaim : Claim S (famD st) W (idx Q) pl 4 := by
    have hga' : node4 W (full1 W) (laneMask W) row (fun l => big (st ++ maps (get 13 8191 (pack 13 U)) l))
        (fun l => chk labs (st ++ maps (get 13 8191 (pack 13 U)) l)) Q pl
        (ext (laneMask W) a (Nat.land (row a) (full1 W)) (base (laneMask W) X0 QO)) = true := by
      rw [hQ, hpl]; exact hga
    refine node4_spec hW hfull (laneMask_ok W) (laneMask_ok' W) h1 h2 hbig hchk Q pl _ hQok ?_ hga'
    rw [hQ, idx_cons]
    exact ext_spec (laneMask_ok W) (h1 a (by omega)) _ _ (base_spec (laneMask_ok W) hX0 QO q1)
  -- back to families
  have hfamQ : fam S (famD st) (idx Q) = famD (P ++ [x]) := by
    ext b
    rw [fam, mem_union, mem_famD, mem_famD, mem_image, hQ, idx_cons, hPe]
    constructor
    · rintro (⟨m, hm, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨m, by simp [hm], rfl⟩
      · rcases mem_insert.mp hi with rfl | hi
        · exact ⟨x, by simp, by rw [hS, Sof, hUa]⟩
        · obtain ⟨i1, i2⟩ := (q2 i).mp hi
          have i3 : i - fl.length < O5.length := by omega
          refine ⟨O5[i - fl.length], by simp, ?_⟩
          have : U.getD i 0 = O5[i - fl.length] := by
            rw [hU, List.getD_eq_getElem?_getD, List.getElem?_append_right i1,
              List.getElem?_eq_getElem i3, Option.getD_some]
          rw [hS, Sof, this]
    · rintro ⟨m, hm, rfl⟩
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with (hm | hm) | rfl
      · exact Or.inl ⟨m, hm, rfl⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
        refine Or.inr ⟨fl.length + k, mem_insert_of_mem ((q2 _).mpr ⟨by omega, by omega⟩), ?_⟩
        rw [hS, Sof, hU, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
        rfl
      · exact Or.inr ⟨a, mem_insert_self _ _, by rw [hS, Sof, hUa]⟩
  intro F hF hPF hFP
  have hcard : #(famD (P ++ [x])) = 9 := by
    have : (P ++ [x]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnP, List.nodup_singleton x, by
        intro b hb c hc
        rw [List.mem_singleton] at hc
        rintro rfl
        exact hdis x hxf (hc ▸ hb)⟩
    rw [famD, List.toFinset_card_of_nodup (nodup_D this ?_), List.length_map, List.length_append, hP8]
    · rfl
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact hPs b hb
      · rw [List.mem_singleton] at hb; rw [hb]
        exact hUs x (by rw [hU]; exact List.mem_append_left _ hxf)
  have hidx : ∀ b ∈ F \ famD (P ++ [x]), ∃ j, a < j ∧ j < fl.length ∧ S j = b := by
    intro b hb
    obtain ⟨hbF, hbP⟩ := mem_sdiff.mp hb
    obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp ((mem_union.mp (hFP hbF)).resolve_left hbP)
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have e1 : a + k < fl.length := by rw [hsplit, List.length_append, ha]; omega
    have e2 : S (a + k) = D (((x :: t) :: B).flatten[k]) := by
      rw [hS, Sof, hU, Sof_append_left _ _ _ e1, hsplit, ha, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
      rfl
    refine ⟨a + k, ?_, e1, e2⟩
    by_contra hn
    have hk0 : a + k = a := by omega
    rw [hk0, hS, Sof, hUa] at e2
    exact hbP (by rw [← e2]; exact (mem_famD _ _).mpr ⟨x, by simp, rfl⟩)
  let g : Block → ℕ := fun b => if h : ∃ j, a < j ∧ j < fl.length ∧ S j = b then h.choose else 0
  have hg : ∀ b ∈ F \ famD (P ++ [x]), a < g b ∧ g b < fl.length ∧ S (g b) = b := by
    intro b hb
    have hx := hidx b hb
    simp only [g, dif_pos hx]
    exact hx.choose_spec
  have hsub : famD (P ++ [x]) ⊆ F := hPF
  have hFe : fam S (famD st) (idx Q ∪ (F \ famD (P ++ [x])).image g) = F := by
    have e : fam S (famD st) (idx Q ∪ (F \ famD (P ++ [x])).image g) =
        fam S (famD st) (idx Q) ∪ ((F \ famD (P ++ [x])).image g).image S := by
      rw [fam, fam, image_union, union_assoc]
    rw [e, hfamQ, image_image]
    have : (F \ famD (P ++ [x])).image (S ∘ g) = F \ famD (P ++ [x]) := by
      ext b
      rw [mem_image]
      constructor
      · rintro ⟨c, hc, rfl⟩; rw [Function.comp, (hg c hc).2.2]; exact hc
      · intro hb; exact ⟨b, hb, (hg b hb).2.2⟩
    rw [this, union_sdiff_of_subset hsub]
  refine hF.good ?_
  rw [← hFe]
  refine hclaim _ ?_ ?_ ?_
  · intro j hj
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
    obtain ⟨g1, g2, g3⟩ := hg b hb
    refine ⟨by omega, ?_⟩
    rw [hpl]
    change ((Nat.shiftRight (row a) W) &&& (full1 fl.length ^^^ full1 (a+1))).testBit (g b) = true
    rw [Nat.testBit_and, Nat.testBit_xor, full1_eq, full1_eq, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true g2, decide_eq_false (by omega),
      h2 a (by omega) (g b) (by omega)]
    · rfl
    · have e1 : S a = D x := by rw [hS, Sof, hUa]
      have e2 : D x ∈ famD (P ++ [x]) := (mem_famD _ _).mpr ⟨x, by simp, rfl⟩
      obtain ⟨hbF, hbP⟩ := mem_sdiff.mp hb
      rw [g3, e1]
      exact hF.lin _ (hsub e2) b hbF fun h => hbP (h ▸ e2)
  · refine le_trans card_image_le ?_
    rw [card_sdiff_of_subset hsub, hcard]
    have := hF.hi; omega
  · intro i hi j hj hne
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hi
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hj
    rw [(hg b hb).2.2, (hg c hc).2.2]
    exact hF.lin b (mem_sdiff.mp hb).1 c (mem_sdiff.mp hc).1 fun h => hne (by rw [h])

/- ### The whole search -/

inductive Cert where
  | V : Cert
  | H : Cert
  | Z (gens : List Nat) (labs : List (List Nat)) : Cert
  | G (gens : List Nat) (sub : Cert) : Cert
  | S (l : List Nat) (sub : Cert) : Cert
  | P (l : List Nat) (sub : Cert) : Cert
  | E : Cert
  | C (c rest : Cert) : Cert

def eqL (a : List Nat) : List Nat → Bool :=
  List.rec (fun b => List.rec true (fun _ _ _ => false) b) (fun x _ ih b =>
    List.rec false (fun y t _ => pick (Nat.beq x y) (ih t) false) b) a

theorem eqL_spec (a b : List ℕ) (h : eqL a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => rfl
    | cons y t => cases h
  | cons x a ih => cases b with
    | nil => cases h
    | cons y t =>
      change pick (Nat.beq x y) (eqL a t) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      rw [(beq_iff _ _).mp h0, ih t h]

def viol1 (κ a : Nat) : Bool := pick (Nat.beq κ 2) (pick (bit a 0) false true)
  (pick (Nat.beq κ 4) (bit a 0) false)

def viol2 (κ a b : Nat) : Bool := pick (Nat.beq a b) false (pick (Nat.beq κ 1) (meets a b)
  (pick (Nat.beq (Nat.land a b) 0) (pick (Nat.beq κ 3) true (Nat.beq κ 4))
    (pick (Nat.beq κ 3) (pick (bit a 0) (bit b 0) (pick (bit b 0) false true)) false)))

/-- The blocks with four points are not in the position `κ`. -/
def viol (κ : Nat) (P : List Nat) : Bool := pick (small P) (some' (fun a => pick (atl 4 a)
  (pick (viol1 κ a) true (some' (fun b => pick (atl 4 b) (viol2 κ a b) false) P)) false) P) false

theorem viol_spec (P : List ℕ) (h : viol κ P = true) (F : Finset Block) (hF : Hyp κ F)
    (hP : famD P ⊆ F) : False := by
  rw [viol, pick_eq] at h
  split_ifs at h with hs
  have hs := small_spec hs
  have h4 : ∀ a ∈ P, atl 4 a = true → D a ∈ F ∧ #(D a) = 4 := by
    intro a ha h
    have h1 := hP ((mem_famD _ _).mpr ⟨a, ha, rfl⟩)
    have h2 := atl_card 4 a (hs a ha) h
    have h3 := hF.size _ h1
    exact ⟨h1, by omega⟩
  have h0 : ∀ a : ℕ, (0 : Fin 13) ∈ D a ↔ bit a 0 = true := by
    intro a
    rw [mem_D, bit_eq]; rfl
  obtain ⟨a, ha, h⟩ := (some_iff _ _).mp h
  rw [pick_eq] at h
  split_ifs at h with ha4
  obtain ⟨haF, ha4⟩ := h4 a ha ha4
  rw [pick_eq] at h
  split_ifs at h with h1
  · obtain ⟨b, hb, hne⟩ := exists_mem_ne
      (show 1 < #(F.filter fun b => #b = 4) by rw [hF.two]; decide) (D a)
    obtain ⟨hbF, hb4⟩ := mem_filter.mp hb
    obtain ⟨-, t2, -, t4⟩ := hF.typ _ haF _ hbF (Ne.symm hne) ha4 hb4
    rw [viol1, pick_eq, pick_eq, pick_eq] at h1
    split_ifs at h1 with k1 k2 k3
    · exact k2 ((h0 a).mp (t2 ((beq_iff _ _).mp k1)).1)
    · exact (t4 ((beq_iff _ _).mp k3)).2.1 ((h0 a).mpr h1)
  · obtain ⟨b, hb, h⟩ := (some_iff _ _).mp h
    rw [pick_eq] at h
    split_ifs at h with hb4
    obtain ⟨hbF, hb4⟩ := h4 b hb hb4
    rw [viol2, pick_eq] at h
    split_ifs at h with hab
    have hab : a ≠ b := fun h => hab ((beq_iff _ _).mpr h)
    obtain ⟨t1, -, t3, t4⟩ := hF.typ _ haF _ hbF
      (fun h => hab (D_inj (hs a ha) (hs b hb) h)) ha4 hb4
    rw [pick_eq] at h
    split_ifs at h with k1
    · exact t1 ((beq_iff _ _).mp k1) (meets_spec (hs a ha) h).2
    · rw [pick_eq] at h
      split_ifs at h with k2
      · have k2 : a &&& b = 0 := (beq_iff _ _).mp k2
        have hn : ¬ (D a ∩ D b).Nonempty := by
          rintro ⟨i, hi⟩
          rw [mem_inter, mem_D, mem_D] at hi
          have := Nat.testBit_and a b i
          rw [k2, hi.1, hi.2, Nat.zero_testBit] at this
          cases this
        rw [pick_eq] at h
        split_ifs at h with k3
        · exact hn (t3 ((beq_iff _ _).mp k3)).1
        · exact hn (t4 ((beq_iff _ _).mp h)).1
      · rw [pick_eq] at h
        split_ifs at h with k3
        have t := (t3 ((beq_iff _ _).mp k3)).2
        rw [h0, h0] at t
        rw [pick_eq, pick_eq] at h
        split_ifs at h with k4 k5
        · exact t.mp k4 h
        · exact k4 (t.mpr k5)

/-- No family contains these blocks: too few blocks through `0` or with four points are left. -/
def vacuous (κ : Nat) (P pool : List Nat) : Bool := pick (viol κ P) true
  (pick (pick (Nat.ble (count (fun m => bit m 0) P) 4)
    (every (fun m => pick (bit m 0) false true) pool) false) true
    (pick (Nat.ble (count (atl 4) P) 1) (every (fun m => pick (atl 4 m) false true) pool) false))

theorem vacuous_spec (P pool : List ℕ) (h : vacuous κ P pool = true) : StateOK κ P pool := by
  classical
  have key : ∀ (Q : Block → Prop) [DecidablePred Q] (f : ℕ → Bool) (n : ℕ),
      (∀ m, Q (D m) → f m = true) → Nat.ble (count f P) n = true →
      every (fun m => pick (f m) false true) pool = true → ∀ F, F ⊆ famD P ∪ famD pool →
      #(F.filter Q) ≤ n := by
    intro Q _ f n hf h1 h2 F hF
    refine le_trans ?_ (Nat.le_of_ble_eq_true h1)
    rw [count_eq, ← List.length_map (f := D)]
    refine le_trans (card_le_card ?_) (List.toFinset_card_le _)
    intro b hb
    obtain ⟨hb, hQ⟩ := mem_filter.mp hb
    rcases mem_union.mp (hF hb) with h3 | h3
    · obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp h3
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, hf m hQ⟩, rfl⟩)
    · obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp h3
      have := (every_iff _ _).mp h2 m hm
      rw [hf m hQ] at this
      cases this
  intro F hF hPF h2
  exfalso
  rw [vacuous, pick_eq] at h
  split_ifs at h with hv
  · exact viol_spec P hv F hF hPF
  rw [pick_eq] at h
  split_ifs at h with h0
  · rw [pick_eq] at h0
    split_ifs at h0 with h1
    have := key (fun b => (0 : Fin 13) ∈ b) (fun m => bit m 0) 4 (fun m hm => by
      rw [bit_eq]; exact (mem_D _ _).mp hm) h1 h0 F h2
    rw [hF.star] at this
    omega
  · rw [pick_eq] at h
    split_ifs at h with h1
    have := key (fun b => #b = 4) (atl 4) 1 (fun m hm => by
      refine atl_spec 4 m ((D m).image Fin.val) ?_ ?_
      · intro j hj
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
        exact (mem_D _ _).mp hi
      · rw [card_image_of_injective _ Fin.val_injective, hm]) h1 h F h2
    rw [hF.two] at this
    omega

def forceP {β : Type} (l : List (List Nat)) : (List (List Nat) → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => forceL a fun a => ih fun as => k (a :: as)) l

theorem forceP_eq {β : Type} (l : List (List Nat)) (k : List (List Nat) → β) : forceP l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a as ih =>
    change forceL a (fun a => forceP as fun as => k (a :: as)) = _
    rw [forceL_eq, ih]

def isNil (l : List (List Nat)) : Bool := List.rec true (fun _ _ _ => false) l

def child (c : List Nat → List Nat → Option (List (List Nat)) → Bool) (P : List Nat)
    (O : List Nat) (B : List (List Nat)) : Bool :=
  List.rec false (fun h _ _ => pick (small (h :: P)) (force (full (h :: P)) fun u =>
    forceL (sieve (fits h u (quads (h :: P))) (flat (O :: B))) fun pool' =>
      forceL (P ++ [h]) fun P' => c P' pool' none) false) O

/-- The states in `Ks` are treated elsewhere. -/
noncomputable def run (κ : Nat) (Ks : List (List Nat × List Nat)) (c : Cert) :
    List Nat → List Nat → Option (List (List Nat)) → Bool :=
  Cert.rec
    (fun P pool o => Option.rec (vacuous κ P pool) (fun _ => false) o)
    (fun P pool o => Option.rec
      (some' (fun K => pick (eqL K.1 P) (eqL K.2 pool) false) Ks) (fun _ => false) o)
    (fun gens labs P pool o => Option.rec (forceP (orbits gens pool) fun parts =>
      pick (symOK gens P pool parts) (go labs P parts) false) (fun _ => false) o)
    (fun gens _ ih P pool o => Option.rec (forceP (orbits gens pool) fun parts =>
      pick (symOK gens P pool parts) (ih P [] (some parts)) false) (fun _ => false) o)
    (fun l _ ih P pool o => Option.rec (pick (force (bits l) fun b => every (bit b) pool)
      (ih P l none) false) (fun _ => false) o)
    (fun l _ ih P pool o => Option.rec (pick (pick (force (bits l) fun b => every (bit b) P)
      (force (bits P) fun b => every (bit b) l) false) (ih l pool none) false) (fun _ => false) o)
    (fun _ _ o => Option.rec false isNil o)
    (fun _ _ ic ir P _ o => Option.rec false (fun parts => List.rec false (fun O B _ =>
      pick (child ic P O B) (ir P [] (some B)) false) parts) o) c

theorem run_spec (Ks : List (List ℕ × List ℕ)) (hK : ∀ K ∈ Ks, StateOK κ K.1 K.2) (c : Cert)
    (P pool : List ℕ) : (run κ Ks c P pool none = true → StateOK κ P pool) ∧
      ∀ parts, run κ Ks c P pool (some parts) = true → ∀ A h t B, parts = A ++ (h :: t) :: B →
        StateOK κ (P ++ [h]) ((h :: t) :: B).flatten := by
  induction c generalizing P pool with
  | V => exact ⟨vacuous_spec P pool, fun _ h => by cases h⟩
  | H =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    obtain ⟨K, hKs, h⟩ := (some_iff _ _).mp h
    rw [pick_eq] at h
    split_ifs at h with h0
    have := hK K hKs
    rwa [eqL_spec _ _ h0, eqL_spec _ _ h] at this
  | Z gens labs =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    change forceP (orbits gens pool) (fun parts =>
      pick (symOK gens P pool parts) (go labs P parts) false) = true at h
    rw [forceP_eq, pick_eq] at h
    split_ifs at h with h0
    exact symOK_spec gens P pool h0 fun A x t B hp => go_spec labs P _ h A x t B hp
  | G gens sub ih =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    change forceP (orbits gens pool) (fun parts =>
      pick (symOK gens P pool parts) (run κ Ks sub P [] (some parts)) false) = true at h
    rw [forceP_eq, pick_eq] at h
    split_ifs at h with h0
    exact symOK_spec gens P pool h0 fun A x t B hp => (ih P []).2 _ h A x t B hp
  | S l sub ih =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    change pick (every (bit (bits l)) pool) (run κ Ks sub P l none) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    intro F hF h1 h2
    refine (ih P l).1 h F hF h1 fun b hb => ?_
    rcases mem_union.mp (h2 hb) with h3 | h3
    · exact mem_union_left _ h3
    · obtain ⟨m, hm, rfl⟩ := (mem_famD _ _).mp h3
      exact mem_union_right _ ((mem_famD _ _).mpr
        ⟨m, (bits_iff _ _).mp ((every_iff _ _).mp h0 m hm), rfl⟩)
  | P l sub ih =>
    refine ⟨fun h => ?_, fun _ h => by cases h⟩
    change pick (pick (every (bit (bits l)) P) (every (bit (bits P)) l) false)
      (run κ Ks sub l pool none) false = true at h
    rw [pick_eq] at h
    split_ifs at h with h0
    rw [pick_eq] at h0
    split_ifs at h0 with h1
    have e : famD l = famD P := by
      ext b
      rw [mem_famD, mem_famD]
      exact ⟨fun ⟨m, hm, e⟩ => ⟨m, (bits_iff _ _).mp ((every_iff _ _).mp h0 m hm), e⟩,
        fun ⟨m, hm, e⟩ => ⟨m, (bits_iff _ _).mp ((every_iff _ _).mp h1 m hm), e⟩⟩
    have := (ih l pool).1 h
    intro F hF k1 k2
    exact this F hF (e ▸ k1) (e ▸ k2)
  | E =>
    refine ⟨fun h => (by cases h), fun parts h A x t B hp => ?_⟩
    subst hp
    cases A <;> cases h
  | C c rest ic ir =>
    refine ⟨fun h => by (cases h), fun parts h A x t B hp => ?_⟩
    cases parts with
    | nil => cases h
    | cons O B' =>
      change pick (child (run κ Ks c) P O B') (run κ Ks rest P [] (some B')) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      cases A with
      | nil =>
        obtain ⟨rfl, rfl⟩ := List.cons.inj hp
        change pick (small (x :: P)) (forceL (sieve (fits x (full (x :: P)) (quads (x :: P)))
          (flat ((x :: t) :: B'))) fun pool' => forceL (P ++ [x]) fun P' => run κ Ks c P' pool' none)
            false = true at h0
        rw [pick_eq] at h0
        split_ifs at h0 with h1
        rw [forceL_eq, forceL_eq, flat_eq] at h0
        exact fits_spec P _ x h1 ((ic _ _).1 h0)
      | cons O' A =>
        obtain ⟨-, hp'⟩ := List.cons.inj hp
        exact (ir P []).2 B' h A x t B hp'

/- #### Parts of the search -/

def dropL (k : Nat) : List (List Nat) → List (List Nat) :=
  Nat.rec (fun l => l) (fun _ ih l => List.rec [] (fun _ t _ => ih t) l) k

theorem dropL_eq (k : ℕ) (l : List (List ℕ)) : dropL k l = l.drop k := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => cases l with
    | nil => rfl
    | cons a t => change dropL k t = _; rw [ih]; rfl

noncomputable def part (κ : Nat) (P : List Nat) (cs : List Cert) : List (List Nat) → Bool :=
  List.rec (fun _ => true) (fun c _ ih parts => List.rec true (fun O B _ =>
    pick (child (run κ [] c) P O B) (ih B) false) parts) cs

theorem child_spec (c : Cert) (P t : List ℕ) (h : ℕ) (B : List (List ℕ))
    (hc : child (run κ [] c) P (h :: t) B = true) :
    StateOK κ (P ++ [h]) ((h :: t) :: B).flatten := by
  change pick (small (h :: P)) (forceL (sieve (fits h (full (h :: P)) (quads (h :: P)))
    (flat ((h :: t) :: B))) fun pool' => forceL (P ++ [h]) fun P' => run κ [] c P' pool' none)
      false = true at hc
  rw [pick_eq] at hc
  split_ifs at hc with h1
  rw [forceL_eq, forceL_eq, flat_eq] at hc
  exact fits_spec P _ h h1 ((run_spec [] (by simp) c _ _).1 hc)

theorem part_spec (cs : List Cert) (P : List ℕ) (parts : List (List ℕ))
    (h : part κ P cs parts = true) (A : List (List ℕ)) (x : ℕ) (t : List ℕ) (B : List (List ℕ))
    (hp : parts = A ++ (x :: t) :: B) (hA : A.length < cs.length) :
    StateOK κ (P ++ [x]) ((x :: t) :: B).flatten := by
  induction cs generalizing parts A with
  | nil => simp at hA
  | cons c cs ih =>
    subst hp
    cases A with
    | nil =>
      change pick (child (run κ [] c) P (x :: t) B) (part κ P cs B) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      exact child_spec c P t x B h0
    | cons O A =>
      change pick (child (run κ [] c) P O (A ++ (x :: t) :: B))
        (part κ P cs (A ++ (x :: t) :: B)) false = true at h
      rw [pick_eq] at h
      split_ifs at h with h0
      exact ih _ h A rfl (by simpa using hA)

/-- The orbits with the numbers from `i` to `j - 1` are done. -/
def Cov (κ : ℕ) (gens P pool : List ℕ) (i j : ℕ) : Prop := ∀ A h t B,
  orbits gens pool = A ++ (h :: t) :: B → i ≤ A.length → A.length < j →
    StateOK κ (P ++ [h]) ((h :: t) :: B).flatten

noncomputable def chunk (κ : Nat) (gens P pool : List Nat) (i : Nat) (cs : List Cert) : Bool :=
  forceP (orbits gens pool) fun parts => part κ P cs (dropL i parts)

def head (gens P pool : List Nat) (n : Nat) : Bool := forceP (orbits gens pool) fun parts =>
  pick (symOK gens P pool parts) (List.rec (fun _ => true) (fun _ _ ih k =>
    pick (Nat.beq k 0) false (ih (Nat.sub k 1))) parts n) false

theorem chunk_spec (gens P pool : List ℕ) (i : ℕ) (cs : List Cert)
    (h : chunk κ gens P pool i cs = true) : Cov κ gens P pool i (i + cs.length) := by
  intro A x t B hp h1 h2
  rw [chunk, forceP_eq, dropL_eq] at h
  refine part_spec cs P _ h (A.drop i) x t B ?_ ?_
  · rw [hp, List.drop_append_of_le_length h1]
  · rw [List.length_drop]; omega

theorem Cov.trans {gens P pool : List ℕ} {i j k : ℕ} (h : Cov κ gens P pool i j)
    (h' : Cov κ gens P pool j k) : Cov κ gens P pool i k := by
  intro A x t B hp h1 h2
  rcases lt_or_ge A.length j with h3 | h3
  · exact h A x t B hp h1 h3
  · exact h' A x t B hp h3 h2

theorem head_spec (gens P pool : List ℕ) (n : ℕ) (h : head gens P pool n = true)
    (hc : Cov κ gens P pool 0 n) : StateOK κ P pool := by
  rw [head, forceP_eq, pick_eq] at h
  split_ifs at h with h0
  have key : ∀ (l : List (List ℕ)) (k : ℕ), (List.rec (fun _ => true) (fun _ _ ih k =>
      pick (Nat.beq k 0) false (ih (Nat.sub k 1))) l : ℕ → Bool) k = true → l.length ≤ k := by
    intro l
    induction l with
    | nil => intro k _; exact Nat.zero_le _
    | cons a l ih =>
      intro k h
      dsimp only at h
      rw [pick_eq] at h
      split_ifs at h with h1
      have h1 : k ≠ 0 := fun h => h1 ((beq_iff _ _).mpr h)
      have := ih (k-1) h
      rw [List.length_cons]; omega
  refine symOK_spec gens P pool h0 fun A x t B hp => hc A x t B hp (Nat.zero_le _) ?_
  have := key _ _ h
  rw [hp, List.length_append, List.length_cons] at this
  omega

/- ### A strict copy, for evaluation in the kernel -/

namespace Strict

/-- The number `n`, with a tag which separates the entries of the caches. -/
def tagged (_ n : Nat) : Nat := n

def force {β : Type} (a : Nat) (k : Nat → β) : β :=
  Nat.rec (Nat.rec (k 0) (fun n _ => k (Nat.succ n)) a)
    (fun r _ => Nat.rec (k 0) (fun n _ => k (tagged r (Nat.succ n))) a) (Nat.mod a 4294967291)

theorem force_eq : @force = @StarSearch.force := by
  funext β a k
  delta force
  generalize Nat.mod a 4294967291 = m
  cases m <;> cases a <;> rfl

def fs {β : Type} (a : Nat) (k : Nat → β) : β :=
  Nat.rec (k 0) (fun n _ => k (Nat.succ n)) a

theorem fs_eq : @fs = @StarSearch.fs := by
  funext β a k; cases a <;> rfl

def forceQ {β : Type} (L : List Blk) : (List Blk → β) → β :=
  List.rec (fun k => k []) (fun e _ ih k => force e.i fun i => force e.K fun K =>
    ih fun L => k (⟨i, K⟩ :: L)) L

theorem forceQ_eq {β : Type} (L : List Blk) (k : List Blk → β) : forceQ L k = k L := by
  induction L generalizing k with
  | nil => rfl
  | cons e L ih =>
    change force e.i (fun i => force e.K fun K => forceQ L fun L => k (⟨i, K⟩ :: L)) = _
    simp only [force_eq, StarSearch.force]
    rw [ih]

def forceL {β : Type} (l : List Nat) : (List Nat → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => force a fun a => ih fun as => k (a :: as)) l

theorem forceL_eq : @forceL = @StarSearch.forceL := by
  funext β l k
  rw [StarSearch.forceL_eq]
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    change force a (fun a => forceL l fun as => k (a :: as)) = _
    simp only [force_eq, StarSearch.force]
    rw [ih]


def look (T p s M q : Nat) : Nat :=
  fs (Nat.land (Nat.shiftRight T (Nat.mul s (Nat.mod (Nat.xor q (Nat.land q (Nat.pred q))) p))) M)
    fun i => pick (bit q i) i (Nat.log2 q)

theorem look_eq : @look = @StarSearch.look := by
  delta look StarSearch.look
  simp only [fs_eq, StarSearch.force, StarSearch.fs]

def lgB (q : Nat) : Nat :=
  look 567079554249379957310324389020172673709139339531168555518487517823286340960701441190367587287516451138845104030617268744018109308568404608388765548123031624607918435241276313045537971717147690029802611804652271563125911366942353412657153677899469842044951553021781383623753728 131 7 127 q

theorem lgB_eq : @lgB = @StarSearch.lgB := by
  delta lgB StarSearch.lgB
  simp only [look_eq, StarSearch.force, StarSearch.fs]

def lgC (q : Nat) : Nat :=
  look 98574912723333443037764400562512715829872869587432006430890033639689250689774254096344170298645178357682131277213406913739559499457319865125200757998180314339459998521258586141342360739454951829591606012704422426543736924897182738586225581818406392327317200749038619109576261753908594644486663097446221908209847774443462351718905529493577510454399780710081013476389069921729574058938465084673175380185913917601268019440774002527920057141167207110498402197240170776594066896690073661571642392051911789078025221528340726686873912533080570472600022452214962139787676911248813848740120678463061556718108657811795853732411360233707969110618129278664263954062206061224264311157134379647725418152865189130616456925221464968581250620193294378213736297028585165973712884845041226543205672428461971363154192343282869625275443220685803335634081480217871944305238953046691121706738432933783177837243098028293019536265758627954435996489600345484384002454414786552488892745388392819972864519519269050711987153721135961352488231450570633889712615556464920786307567338905922714220210659841467237559689958883284605716584624516093299938743467094603197037793434811271129896428898337698261042852590056575785983197221242136985135032869645079810902585677147629717550272348075695791356237932055000323910972090684370046798463354582018860587153686275496532205955996274698647406969501024353291858196156870889418805895542665559166029558366071853572554856933294370067805082309589793634808393360696298679152911225749626568278851996048988688241409896054644595544005387087723921238572393439700275850749491073832784462403379531801404266980102102261339106836480 541 10 1023 q

theorem lgC_eq : @lgC = @StarSearch.lgC := by
  delta lgC StarSearch.lgC
  simp only [look_eq, StarSearch.force, StarSearch.fs]

def ext (LM i K : Nat) (cs : List Nat) : List Nat :=
  List.rec [] (fun X _ ih => force (Nat.land (Nat.shiftRight X i) LM) fun v =>
    Nat.rec (fun _ => ih) (fun _ go v => pick (Nat.beq v 0) ih (fs (lgC v) fun c =>
      force (Nat.xor X (Nat.land X (Nat.shiftLeft K c))) fun X' =>
      force (drop v c) fun v' => X' :: go v')) 6 v) cs

theorem ext_eq : @ext = @StarSearch.ext := by
  delta ext StarSearch.ext
  simp only [force_eq, fs_eq, lgC_eq, StarSearch.force, StarSearch.fs]

def atl (k : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih x => pick (Nat.beq x 0) false
    (fs (drop x (lgB x)) ih)) k

theorem atl_eq : @atl = @StarSearch.atl := by
  delta atl StarSearch.atl
  simp only [fs_eq, lgB_eq, StarSearch.force, StarSearch.fs]

def kidsA (W FULL tag : Nat) (row : Nat → Nat) (n : Nat) : Nat → Nat → List Kid → List Kid :=
  Nat.rec (fun _ _ t => t) (fun _ go q rem t => pick (Nat.beq q 0) t
    (fs (lgB q) fun i => lz (row i) fun e => force (drop rem i) fun rem' =>
      ⟨i, Nat.land e FULL, Nat.lor tag (Nat.land rem' (Nat.shiftRight e W))⟩ ::
        go (drop q i) rem' t)) n

theorem kidsA_eq : @kidsA = @StarSearch.kidsA := by
  delta kidsA StarSearch.kidsA
  simp only [force_eq, fs_eq, lgB_eq, StarSearch.force, StarSearch.fs]

def kidsW (FULL tag : Nat) (row tr : Nat → Nat) (k n : Nat) : Nat → List Kid → List Kid :=
  Nat.rec (fun _ t => t) (fun _ go q t => pick (Nat.beq q 0) t
    (fs (lgB q) fun i => lz (row i) fun e => fs (drop q i) fun q' =>
      lz (Nat.land q' (tr e)) fun np =>
      pick (atl k np) (⟨i, Nat.land e FULL, Nat.lor tag np⟩ :: go q' t) (go q' t))) n

theorem kidsW_eq : @kidsW = @StarSearch.kidsW := by
  delta kidsW StarSearch.kidsW
  simp only [atl_eq, fs_eq, lgB_eq, StarSearch.force, StarSearch.fs]

def split (X : Nat) (lf : Nat → List Kid → List Kid) (Ls : List Nat) :
    Nat → Nat → List Kid → List Kid :=
  List.rec (fun need q t => pick (Nat.beq need 0) (lf q t) t) (fun l _ ih need q t =>
    pick (Nat.beq q 0) t (pick (Nat.beq need 0) (lf q t)
      (force (Nat.land q (Nat.shiftRight X l)) fun a =>
        ih (Nat.sub need 1) a (ih need (Nat.xor q a) t)))) Ls

theorem split_eq : @split = @StarSearch.split := by
  delta split StarSearch.split
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def everyK (f : Nat → Nat → Nat → Bool) (L : List Kid) : Bool :=
  List.rec true (fun e _ ih => pick (force e.i fun i => force e.K fun K => force e.np fun np =>
    f i K np) ih false) L

theorem everyK_eq : @everyK = @StarSearch.everyK := by
  delta everyK StarSearch.everyK
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def body (W FULL LM : Nat) (row : Nat → Nat) (en mo : Nat → Nat → Nat → Nat) (k : Nat)
    (sub : List Blk → Nat → List Nat → Bool) (big : List Nat → Bool) (Q : List Blk) (pool : Nat)
    (cs : List Nat) : Bool :=
  List.rec (big (Q.map Blk.i)) (fun X _ _ => tally W X fun b0 b1 b2 =>
    force (Nat.land pool FULL) fun pool =>
    lz (Nat.land pool (en b0 b1 b2)) fun pe => force (Nat.xor pool pe) fun lo =>
    force (Nat.xor pe (Nat.land pe (mo b0 b1 b2))) fun ex =>
    pick (Nat.beq (Nat.lor lo ex) 0) true
      (everyK (fun i K np => sub (⟨i, K⟩ :: Q) np (ext LM i K cs))
        (kidsA W FULL 0 row W lo pool
          (split X (kidsW FULL 0 row (fun e => Nat.shiftRight e W) k W) (shifts W) k ex [])))) cs

theorem body_eq : @body = @StarSearch.body := by
  delta body StarSearch.body
  simp only [everyK_eq, ext_eq, force_eq, kidsA_eq, kidsW_eq, split_eq, StarSearch.force,
    StarSearch.fs]

def allBits (p : Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih q => pick (Nat.beq q 0) true
    (fs (lgB q) fun j => pick (p j) (fs (drop q j) ih) false)) n

theorem allBits_eq : @allBits = @StarSearch.allBits := by
  delta allBits StarSearch.allBits
  simp only [fs_eq, lgB_eq, StarSearch.force, StarSearch.fs]

def laneOf (LM X i : Nat) : Nat := force (Nat.land (Nat.shiftRight X i) LM) lgC

theorem laneOf_eq : @laneOf = @StarSearch.laneOf := by
  delta laneOf StarSearch.laneOf
  simp only [force_eq, lgC_eq, StarSearch.force, StarSearch.fs]

def last (W FULL LM i K : Nat) (fin : Nat → Bool) (cs : List Nat) : Nat → Bool :=
  List.rec (fun np => fin np) (fun X _ ih np =>
    pick (bit (N2 W FULL X) i) (pick (bit (N1 W FULL X) i) (ih np)
        (force (Nat.land np (Nat.land (N2 W FULL X) (Nat.lor (N1 W FULL X)
          (Nat.land K (Nat.shiftRight X (laneOf LM X i)))))) fun np' => pick (Nat.beq np' 0) true (ih np')))
      (force (Nat.land np (N1 W FULL X)) fun np' => pick (Nat.beq np' 0) true (ih np'))) cs

theorem last_eq : @last = @StarSearch.last := by
  delta last StarSearch.last
  simp only [force_eq, laneOf_eq, StarSearch.force, StarSearch.fs]

def fin2 (W FULL : Nat) (big chk : List Nat → Bool) (Q : List Blk) (i np : Nat) : Bool :=
  pick (big (i :: Q.map Blk.i)) true (pick (Nat.beq (Nat.shiftRight np W) 0)
    (allBits (fun j => chk (j :: i :: Q.map Blk.i)) W (Nat.land np FULL)) false)

theorem fin2_eq : @fin2 = @StarSearch.fin2 := by
  delta fin2 StarSearch.fin2
  simp only [allBits_eq, StarSearch.force, StarSearch.fs]

def pairs (W X LM : Nat) (row : Nat → Nat) (f : Nat → Nat → Nat → Bool) (n : Nat) : Nat → Bool :=
  Nat.rec (fun _ => true) (fun _ ih q => pick (Nat.beq q 0) true
    (fs (lgB q) fun i => lz (row i) fun e => fs (drop q i) fun q' =>
      force (Nat.land (Nat.land q' e) (Nat.land (Nat.shiftRight e W)
        (Nat.shiftRight X (laneOf LM X i)))) fun np =>
      pick (Nat.beq np 0) (ih q') (pick (f i e np) (ih q') false))) n

theorem pairs_eq : @pairs = @StarSearch.pairs := by
  delta pairs StarSearch.pairs
  simp only [force_eq, fs_eq, laneOf_eq, lgB_eq, StarSearch.force, StarSearch.fs]

def node2 (W FULL LM : Nat) (row : Nat → Nat) (big chk : List Nat → Bool) (Q : List Blk)
    (pool : Nat) (cs : List Nat) : Bool :=
  List.rec (big (Q.map Blk.i)) (fun X rest _ =>
    force (Nat.land (Nat.land pool FULL) (N1 W FULL X)) fun lo =>
    force (Nat.xor (Nat.land (Nat.land pool FULL) (N2 W FULL X)) lo) fun ex =>
    pick (pairs W X LM row (fun i K np => last W FULL LM i K (fin2 W FULL big chk Q i) rest np) W ex)
      (everyK (fun i K np => last W FULL LM i K (fin2 W FULL big chk Q i) rest np)
        (kidsA W FULL (one W) row W lo (Nat.land pool FULL) [])) false) cs

theorem node2_eq : @node2 = @StarSearch.node2 := by
  delta node2 StarSearch.node2
  simp only [everyK_eq, fin2_eq, force_eq, kidsA_eq, last_eq, pairs_eq, StarSearch.force,
    StarSearch.fs]

def node3 (W FULL LM : Nat) (row : Nat → Nat) (big chk : List Nat → Bool) :
    List Blk → Nat → List Nat → Bool :=
  body W FULL LM row g2 g3 2 (node2 W FULL LM row big chk) big

theorem node3_eq : @node3 = @StarSearch.node3 := by
  delta node3 StarSearch.node3
  simp only [body_eq, node2_eq, StarSearch.force, StarSearch.fs]

def node4 (W FULL LM : Nat) (row : Nat → Nat) (big chk : List Nat → Bool) :
    List Blk → Nat → List Nat → Bool :=
  body W FULL LM row g3 g4 3 (node3 W FULL LM row big chk) big

theorem node4_eq : @node4 = @StarSearch.node4 := by
  delta node4 StarSearch.node4
  simp only [body_eq, node3_eq, StarSearch.force, StarSearch.fs]

def rowLoop (FULL W : Nat) (Hs : List Nat) : Nat → Nat → Nat → Nat :=
  List.rec (fun _ o t => Nat.lor o (Nat.shiftLeft (Nat.xor FULL t) W)) (fun h _ ih m o t =>
    force (Nat.shiftRight m 1) fun m' => pick (Nat.beq (Nat.land m 1) 0) (ih m' o t)
      (force (Nat.lor t (Nat.land o h)) fun t' => force (Nat.lor o h) fun o' => ih m' o' t')) Hs

theorem rowLoop_eq : @rowLoop = @StarSearch.rowLoop := by
  delta rowLoop StarSearch.rowLoop
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def clq (l : List Nat) : List Nat → Nat → Nat → Bool :=
  List.rec (fun _ k _ => Nat.beq k 0) (fun b _ ih ch k n => pick (Nat.beq k 0) true
    (pick (Nat.ble k n) (force (Nat.sub n 1) fun n' =>
      pick (every (meets b) ch) (pick (ih (b :: ch) (Nat.sub k 1) n') true (ih ch k n')) (ih ch k n'))
        false)) l

theorem clq_eq : @clq = @StarSearch.clq := by
  delta clq StarSearch.clq
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def big (l : List Nat) : Bool := pick (clq l [] 7 13) true (deg6 l)

theorem big_eq : @big = @StarSearch.big := by
  delta big StarSearch.big
  simp only [clq_eq, StarSearch.force, StarSearch.fs]

def labOK (l : List Nat) (q : Nat) (cs : List Nat) : Bool :=
  pick (isPerm q) (pick (every (fun b => force (colOf cs b) fun c => every (fun i =>
    pick (bit b i) (some' (fun j => pick (Nat.beq (Nat.mod (Nat.add (dig q i) (dig q j)) 13) c)
      (some' (fun a => pick (bit a i) (bit a j) false) l) false) thirteen) true) thirteen) l)
    (every (fun a => every (fun b => pick (Nat.beq a b) true (pick (Nat.beq (Nat.land a b) 0) true
      (pick (Nat.beq (colOf cs a) (colOf cs b)) false (Nat.ble (Nat.add (colOf cs a) 1) 13)))) l) l)
      false) false

theorem labOK_eq : @labOK = @StarSearch.labOK := by
  delta labOK StarSearch.labOK
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def labels (labs : List (List Nat)) (l : List Nat) : Bool :=
  some' (fun lb => List.rec false (fun q cs _ => labOK l q cs) lb) labs

theorem labels_eq : @labels = @StarSearch.labels := by
  delta labels StarSearch.labels
  simp only [labOK_eq, StarSearch.force, StarSearch.fs]

def chk (labs : List (List Nat)) (l : List Nat) : Bool := pick (big l) true (labels labs l)

theorem chk_eq : @chk = @StarSearch.chk := by
  delta chk StarSearch.chk
  simp only [big_eq, labels_eq, StarSearch.force, StarSearch.fs]

def stepG {β : Type} (gens : List Nat) (y : Nat) (k : Nat → List Nat → β) : Nat → List Nat → β :=
  List.rec (fun seen todo => k seen todo) (fun g _ ih seen todo => force (act g y) fun z =>
    pick (bit seen z) (ih seen todo) (force (Nat.lor seen (one z)) fun s => ih s (z :: todo))) gens

theorem stepG_eq : @stepG = @StarSearch.stepG := by
  delta stepG StarSearch.stepG
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def orb (gens : List Nat) (n : Nat) : List Nat → Nat → List Nat → List Nat :=
  Nat.rec (fun _ _ acc => acc) (fun _ ih todo seen acc => List.rec acc (fun y rest _ =>
    stepG gens y (fun seen todo => ih todo seen (y :: acc)) seen rest) todo) n

theorem orb_eq : @orb = @StarSearch.orb := by
  delta orb StarSearch.orb
  simp only [stepG_eq, StarSearch.force, StarSearch.fs]

def mkParts (gens : List Nat) (n : Nat) : List Nat → List (List Nat) :=
  Nat.rec (fun _ => []) (fun _ ih pool => List.rec [] (fun x _ _ =>
    forceL (orb gens 600 [x] (one x) []) fun O => force (bits O) fun b => O ::
      forceL (sieve (fun m => pick (bit b m) false true) pool) ih) pool) n

theorem mkParts_eq : @mkParts = @StarSearch.mkParts := by
  delta mkParts StarSearch.mkParts
  simp only [force_eq, forceL_eq, orb_eq, StarSearch.force, StarSearch.fs]

def orbits (gens pool : List Nat) : List (List Nat) :=
  List.rec (List.rec [] (fun a _ ih => [a] :: ih) pool) (fun _ _ _ => mkParts gens 600 pool) gens

theorem orbits_eq : @orbits = @StarSearch.orbits := by
  delta orbits StarSearch.orbits
  simp only [mkParts_eq, StarSearch.force, StarSearch.fs]

def symOK (gens P pool : List Nat) (parts : List (List Nat)) : Bool :=
  pick (Nat.ble (count (fun _ => true) P) 8)
    (pick (every (fun g => pick (isPerm g) (pick (Nat.beq (dig g 0) 0)
      (every (fun m => some' (Nat.beq (act g m)) P) P) false) false) gens)
    (pick (every (fun O => force (bits O) fun b =>
      every (fun g => every (fun m => bit b (act g m)) O) gens) parts)
      (force (List.rec 0 (fun O _ ih => Nat.lor (bits O) ih) parts) fun b => every (bit b) pool)
      false) false) false

theorem symOK_eq : @symOK = @StarSearch.symOK := by
  delta symOK StarSearch.symOK
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def quads (P : List Nat) : Bool := pick (nd P) (Nat.ble 2 (count (atl 4) P)) false

theorem quads_eq : @quads = @StarSearch.quads := by
  delta quads StarSearch.quads
  simp only [atl_eq, StarSearch.force, StarSearch.fs]

def fits (h u : Nat) (q : Bool) (m : Nat) : Bool :=
  pick (atl 2 (Nat.land m h)) false (pick (Nat.beq (Nat.land m u) 0) (pick q
    (pick (atl 4 (Nat.land m 8191)) false true) true) false)

theorem fits_eq : @fits = @StarSearch.fits := by
  delta fits StarSearch.fits
  simp only [atl_eq, StarSearch.force, StarSearch.fs]

def base (LM X0 : Nat) (QO : List Blk) : List Nat :=
  List.rec [X0] (fun b _ ih => ext LM b.i b.K ih) QO

theorem base_eq : @base = @StarSearch.base := by
  delta base StarSearch.base
  simp only [ext_eq, StarSearch.force, StarSearch.fs]

def goAt (labs : List (List Nat)) (st : List Nat) (W N FULL LM MT : Nat) (row : Nat → Nat)
    (QO : List Blk) (cs : List Nat) (a : Nat) : Bool :=
  force (Nat.land (row a) FULL) fun K =>
    node4 W FULL LM row (fun l => big (st ++ maps (get 13 8191 MT) l))
      (fun l => chk labs (st ++ maps (get 13 8191 MT) l)) (⟨a, K⟩ :: QO)
      (Nat.land (Nat.shiftRight (row a) W) (Nat.xor (full1 N) (full1 (Nat.add a 1))))
      (ext LM a K cs)

theorem goAt_eq : @goAt = @StarSearch.goAt := by
  delta goAt StarSearch.goAt
  simp only [big_eq, chk_eq, ext_eq, force_eq, node4_eq, StarSearch.force,
    StarSearch.fs]

def goLoop (f : Nat → Bool) (parts : List (List Nat)) : Nat → Bool :=
  List.rec (fun _ => true) (fun O _ ih a => List.rec (ih a)
    (fun _ _ _ => pick (f a) (force (Nat.add a (len O)) ih) false) O) parts

theorem goLoop_eq : @goLoop = @StarSearch.goLoop := by
  delta goLoop StarSearch.goLoop
  simp only [force_eq, StarSearch.force, StarSearch.fs]

def rowTab (U : List Nat) (W : Nat) (Hs : List Nat) : Nat :=
  pack (Nat.mul 2 W) (maps (fun m => rowLoop (full1 W) W Hs m 0 0) U)

theorem rowTab_eq : @rowTab = @StarSearch.rowTab := by
  delta rowTab StarSearch.rowTab
  simp only [rowLoop_eq, StarSearch.force, StarSearch.fs]

def firstLanes (st : List Nat) (W : Nat) (Hs : List Nat) : Nat :=
  pack W (maps (fun s => Nat.xor (full1 W) (Nat.land (rowLoop (full1 W) W Hs s 0 0) (full1 W))) st ++
    [full1 W])

theorem firstLanes_eq : @firstLanes = @StarSearch.firstLanes := by
  delta firstLanes StarSearch.firstLanes
  simp only [rowLoop_eq, StarSearch.force, StarSearch.fs]

def go (labs : List (List Nat)) (P : List Nat) (parts : List (List Nat)) : Bool :=
  forceL (List.take 5 P) fun st => forceL (List.drop 5 P) fun O5 => forceL (flat parts) fun fl =>
  forceL (fl ++ O5) fun U => force (len U) fun W => forceL (maps (has U) thirteen) fun Hs =>
  force (rowTab U W Hs) fun TAB => force (pack 13 U) fun MT =>
  force (firstLanes st W Hs) fun X0 =>
  pick (pick (Nat.beq (len P) 8) (pick (pick (small U) (small P) false) (pick (nd P)
    (force (bits P) fun b => every (fun m => pick (bit b m) false true) fl) false) false) false)
    (force (len fl) fun N => force (full1 W) fun FULL => force (laneMask W) fun LM =>
      force (Nat.mul 2 W) fun W2 => force (full1 (Nat.mul 2 W)) fun F2 =>
      forceQ (placed (get W2 F2 TAB) FULL O5 N) fun QO =>
        goLoop (goAt labs st W N FULL LM MT (get W2 F2 TAB) QO (base LM X0 QO)) parts 0) false

theorem go_eq : @go = @StarSearch.go := by
  delta go StarSearch.go
  simp only [base_eq, firstLanes_eq, force_eq, forceL_eq, goAt_eq, goLoop_eq,
    rowTab_eq, StarSearch.force, StarSearch.fs, forceQ_eq]

def viol (κ : Nat) (P : List Nat) : Bool := pick (small P) (some' (fun a => pick (atl 4 a)
  (pick (viol1 κ a) true (some' (fun b => pick (atl 4 b) (viol2 κ a b) false) P)) false) P) false

theorem viol_eq : @viol = @StarSearch.viol := by
  delta viol StarSearch.viol
  simp only [atl_eq, StarSearch.force, StarSearch.fs]

def vacuous (κ : Nat) (P pool : List Nat) : Bool := pick (viol κ P) true
  (pick (pick (Nat.ble (count (fun m => bit m 0) P) 4)
    (every (fun m => pick (bit m 0) false true) pool) false) true
    (pick (Nat.ble (count (atl 4) P) 1) (every (fun m => pick (atl 4 m) false true) pool) false))

theorem vacuous_eq : @vacuous = @StarSearch.vacuous := by
  delta vacuous StarSearch.vacuous
  simp only [atl_eq, viol_eq, StarSearch.force, StarSearch.fs]

def forceP {β : Type} (l : List (List Nat)) : (List (List Nat) → β) → β :=
  List.rec (fun k => k []) (fun a _ ih k => forceL a fun a => ih fun as => k (a :: as)) l

theorem forceP_eq : @forceP = @StarSearch.forceP := by
  delta forceP StarSearch.forceP
  simp only [forceL_eq, StarSearch.force, StarSearch.fs]

def child (c : List Nat → List Nat → Option (List (List Nat)) → Bool) (P : List Nat)
    (O : List Nat) (B : List (List Nat)) : Bool :=
  List.rec false (fun h _ _ => pick (small (h :: P)) (force (full (h :: P)) fun u =>
    forceL (sieve (fits h u (quads (h :: P))) (flat (O :: B))) fun pool' =>
      forceL (P ++ [h]) fun P' => c P' pool' none) false) O

theorem child_eq : @child = @StarSearch.child := by
  delta child StarSearch.child
  simp only [fits_eq, force_eq, forceL_eq, quads_eq, StarSearch.force, StarSearch.fs]

noncomputable def run (κ : Nat) (Ks : List (List Nat × List Nat)) (c : Cert) :
    List Nat → List Nat → Option (List (List Nat)) → Bool :=
  Cert.rec
    (fun P pool o => Option.rec (vacuous κ P pool) (fun _ => false) o)
    (fun P pool o => Option.rec
      (some' (fun K => pick (eqL K.1 P) (eqL K.2 pool) false) Ks) (fun _ => false) o)
    (fun gens labs P pool o => Option.rec (forceP (orbits gens pool) fun parts =>
      pick (symOK gens P pool parts) (go labs P parts) false) (fun _ => false) o)
    (fun gens _ ih P pool o => Option.rec (forceP (orbits gens pool) fun parts =>
      pick (symOK gens P pool parts) (ih P [] (some parts)) false) (fun _ => false) o)
    (fun l _ ih P pool o => Option.rec (pick (force (bits l) fun b => every (bit b) pool)
      (ih P l none) false) (fun _ => false) o)
    (fun l _ ih P pool o => Option.rec (pick (pick (force (bits l) fun b => every (bit b) P)
      (force (bits P) fun b => every (bit b) l) false) (ih l pool none) false) (fun _ => false) o)
    (fun _ _ o => Option.rec false isNil o)
    (fun _ _ ic ir P _ o => Option.rec false (fun parts => List.rec false (fun O B _ =>
      pick (child ic P O B) (ir P [] (some B)) false) parts) o) c

theorem run_eq : @run = @StarSearch.run := by
  delta run StarSearch.run
  simp only [child_eq, force_eq, forceP_eq, go_eq, orbits_eq, symOK_eq, vacuous_eq,
    StarSearch.force, StarSearch.fs]

noncomputable def part (κ : Nat) (P : List Nat) (cs : List Cert) : List (List Nat) → Bool :=
  List.rec (fun _ => true) (fun c _ ih parts => List.rec true (fun O B _ =>
    pick (child (run κ [] c) P O B) (ih B) false) parts) cs

theorem part_eq : @part = @StarSearch.part := by
  delta part StarSearch.part
  simp only [child_eq, run_eq, StarSearch.force, StarSearch.fs]

noncomputable def chunk (κ : Nat) (gens P pool : List Nat) (i : Nat) (cs : List Cert) : Bool :=
  forceP (orbits gens pool) fun parts => part κ P cs (dropL i parts)

theorem chunk_eq : @chunk = @StarSearch.chunk := by
  delta chunk StarSearch.chunk
  simp only [forceP_eq, orbits_eq, part_eq, StarSearch.force, StarSearch.fs]

def head (gens P pool : List Nat) (n : Nat) : Bool := forceP (orbits gens pool) fun parts =>
  pick (symOK gens P pool parts) (List.rec (fun _ => true) (fun _ _ ih k =>
    pick (Nat.beq k 0) false (ih (Nat.sub k 1))) parts n) false

theorem head_eq : @head = @StarSearch.head := by
  delta head StarSearch.head
  simp only [forceP_eq, orbits_eq, symOK_eq, StarSearch.force, StarSearch.fs]

end Strict

/- ### The conclusion -/

/-- All blocks with three or four points. -/
def allB : List Nat := Nat.rec [] (fun n ih =>
  pick (pick (atl 3 n) (pick (atl 5 n) false true) false) (n :: ih) ih) 8192

theorem mem_allB (b : Block) (hb : #b = 3 ∨ #b = 4) : b ∈ famD allB := by
  obtain ⟨m, hm, hbit⟩ : ∃ m < 2^13, ∀ i : Fin 13, m.testBit i = decide (i ∈ b) :=
    ⟨Nat.ofBits fun i : Fin 13 => decide (i ∈ b), Nat.ofBits_lt_two_pow _,
      fun i => Nat.testBit_ofBits_lt _ _ i.isLt⟩
  have hD : D m = b := by ext i; rw [mem_D, hbit, decide_eq_true_eq]
  have h3 : atl 3 m = true := by
    obtain ⟨s, hs, hc⟩ := exists_subset_card_eq (show 3 ≤ #b by omega)
    refine atl_spec 3 m (s.image Fin.val) ?_ ?_
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      rw [hbit, decide_eq_true_eq]; exact hs hi
    · rw [card_image_of_injective _ Fin.val_injective, hc]
  have h5 : atl 5 m = false := by
    rw [Bool.eq_false_iff]
    intro h
    have := atl_card 5 m hm h
    rw [hD] at this; omega
  have key : ∀ n, m < n → m ∈ (Nat.rec [] (fun n ih =>
      pick (pick (atl 3 n) (pick (atl 5 n) false true) false) (n :: ih) ih) n : List Nat) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro h
      dsimp only
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · have := ih h
        rw [pick_eq]; split_ifs
        · exact List.mem_cons_of_mem _ this
        · exact this
      · rw [h3, h5]; exact List.mem_cons_self
  exact (mem_famD _ _).mpr ⟨m, key 8192 hm, hD⟩

theorem Col.fin {F : Finset Block} (h : Col F) : ∃ c : Block → Fin 6,
    ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  obtain ⟨T, c, h1, h2, h3⟩ := h
  refine ⟨fun a => if h : c a ∈ T then Fin.castLE h1 (T.equivFin ⟨c a, h⟩) else 0, ?_⟩
  intro a ha b hb hne hm he
  dsimp only at he
  rw [dif_pos (h2 a ha), dif_pos (h2 b hb)] at he
  have := T.equivFin.injective (Fin.castLE_injective h1 he)
  exact h3 a ha b hb hne hm (congrArg Subtype.val this)

theorem done (h : StateOK κ [] allB) (F : Finset Block) (hF : Hyp κ F) :
    (∃ c : Block → Fin 6, ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
    (∃ (q : Equiv.Perm (Fin 13)) (c : Block → Fin 13),
      (∀ b ∈ F, ∀ i ∈ b, ∃ j : Fin 13, q i + q j = c b ∧ ∃ a ∈ F, i ∈ a ∧ j ∈ a) ∧
      ∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∨
    ∃ K ⊆ F, #K = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty := by
  rcases h F hF (by intro b hb; simp [famD] at hb)
    (fun b hb => mem_union_right _ (mem_allB b (hF.size b hb))) with h | h | h
  · exact Or.inl h.fin
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

open Cert

theorem chunkS {gens P pool : List ℕ} {i : ℕ} {cs : List Cert}
    (h : Strict.chunk κ gens P pool i cs = true) : Cov κ gens P pool i (i + cs.length) :=
  chunk_spec gens P pool i cs (by rw [← Strict.chunk_eq]; exact h)

theorem headS {gens P pool : List ℕ} {n : ℕ} (h : Strict.head gens P pool n = true)
    (hc : Cov κ gens P pool 0 n) : StateOK κ P pool :=
  head_spec gens P pool n (by rw [← Strict.head_eq]; exact h) hc

/- ### The computation -/

def zP0 : List Nat := [51,1033,133,4609,2305,780,2068]
set_option maxRecDepth 100000 in
def zq0 : List Nat := [4106,2562,416,168,1552,4384,4368,4136,400,1538,4354,152,1060,4120,2592,386,1030,138,1568,1282,4132,
  642,1312,2058,672,1296,4102,2088,656,1184,2178,1154,5152,6176,4226,3104,4240,3074,4256,5136,6146,
  2208,1168,5122,7168,6272,3200,5248,4232,3584,4480,2184,1664,5376,2688,1408,5124,6152,608,74,578,352,
  336,70,104,592,322,100,88,4192,208,1090,224,1104,4162,2144,194,1120,4176,2114,1216,5184,6208,2240,
  4288,3136,4168,2624,448,1092,200,1600,4416,704,1344,4164,2120]
def zg0 : List Nat := [3021700452356688,3021700456550928]
set_option maxRecDepth 100000 in
def zh0 : Strict.head zg0 zP0 zq0 45 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_0 : List Cert := [P [4609,133,51,1033,2305,780,2068,1568] (Z [2158494975625488] [])]
set_option maxRecDepth 100000 in
def zt0_0 : Strict.chunk 1 zg0 zP0 zq0 0 zc0_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_1 : List Cert := [P [51,1033,133,4609,2305,780,2088,2068] (Z [] [])]
set_option maxRecDepth 100000 in
def zt0_1 : Strict.chunk 1 zg0 zP0 zq0 1 zc0_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_2 : List Cert := [P [4609,51,2305,133,1033,780,386,2068] (Z [3021700456550928] [])]
set_option maxRecDepth 100000 in
def zt0_2 : Strict.chunk 1 zg0 zP0 zq0 2 zc0_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_3 : List Cert := [P [1033,51,133,2305,4609,780,2068,642] (Z [] [])]
set_option maxRecDepth 100000 in
def zt0_3 : Strict.chunk 1 zg0 zP0 zq0 3 zc0_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_4 : List Cert := [P [133,51,1033,4609,2305,780,4120,2068] (Z [3582863699358288] [])]
set_option maxRecDepth 100000 in
def zt0_4 : Strict.chunk 1 zg0 zP0 zq0 4 zc0_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_5 : List Cert := [P [51,4609,133,2305,1033,780,2068,1282] (Z [] [])]
set_option maxRecDepth 100000 in
def zt0_5 : Strict.chunk 1 zg0 zP0 zq0 5 zc0_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_6 : List Cert := [P [133,4609,51,2305,1033,780,2068,1296] (Z [3582863699358288] [])]
set_option maxRecDepth 100000 in
def zt0_6 : Strict.chunk 1 zg0 zP0 zq0 6 zc0_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_7 : List Cert := [P [51,1033,4609,133,2305,2068,780,400] (Z [3582863699358288,3021700456550928] [])]
set_option maxRecDepth 100000 in
def zt0_7 : Strict.chunk 1 zg0 zP0 zq0 7 zc0_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_8 : List Cert := [P [4609,51,1033,133,2305,780,656,2068] (Z [3582863699358288] [])]
set_option maxRecDepth 100000 in
def zt0_8 : Strict.chunk 1 zg0 zP0 zq0 8 zc0_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_9 : List Cert := [P [2305,1033,51,133,4609,780,4102,2068] (Z [3318916488180288] [[2456060225529603,36885,16532,817,
  2130,73750,57351,86018,98820,34856,67851,12481,65639,33098]])]
set_option maxRecDepth 100000 in
def zt0_9 : Strict.chunk 1 zg0 zP0 zq0 9 zc0_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_10 : List Cert := [P [2305,4609,51,1033,133,780,4226,2068] (Z [] [])]
set_option maxRecDepth 100000 in
def zt0_10 : Strict.chunk 1 zg0 zP0 zq0 10 zc0_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_11 : List Cert := [P [1033,51,4609,133,2305,2208,780,2068] (Z [3021700456550928] [[2456060225529603,16533,820,73751,
  2134,36882,25601,66698,3330,1609,86020,35333,12488,33089],[2014666458577968,16530,825,73756,2128,
  36883,25600,66693,33836,1608,81985,35330,12484,33094],[2627865576311883,16529,818,73751,2137,36886,
  25606,66692,33832,3339,1601,35335,12482,33092]]), P [1033,133,51,4609,2305,780,5122,2068] (Z
  [3021700456550928] [])]
set_option maxRecDepth 100000 in
def zt0_11 : Strict.chunk 1 zg0 zP0 zq0 11 zc0_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_12 : List Cert := [P [51,133,4609,1033,2305,780,3074,2068] (Z [] []), P [2305,51,4609,133,1033,1168,780,2068] (Z
  [3582863699358288] []), P [51,4609,133,1033,2305,780,2068,5136] (Z [3021700456550928,
  3021700452356688] []), P [51,4609,133,2305,1033,2068,7168,780] (Z [3582863699358288,
  3021700452356688] []), P [1033,51,4609,2305,133,2068,780,3200] (Z [3582863699358288] []), P [4609,
  51,2305,133,1033,2068,5248,780] (Z [3582863699358288,3021700452356688] [])]
set_option maxRecDepth 100000 in
def zt0_12 : Strict.chunk 1 zg0 zP0 zq0 13 zc0_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc0_13 : List Cert := [P [2305,4609,51,133,1033,1664,2068,780] (Z [3582863699358288] []), P [51,1033,2305,133,4609,2068,
  780,6152] (Z [3582863699358288] []), P [1033,2305,51,4609,133,780,1408,2068] (Z [3582863699358288]
  []), P [4609,51,1033,2305,133,780,2068,2688] (Z [3582863699358288] []), P [4609,51,2305,133,1033,
  780,5376,2068] (Z [3582863699358288,3021700452356688] []), P [1033,51,2305,133,4609,780,2068,5124]
  (Z [3021700456550928,3582863699358288] [[2456060225529603,16529,820,36883,2130,73751,34306,25604,
  66698,1125,5376,12488,33089,81987],[2014666458577968,16530,825,36884,2128,73756,33836,25600,66693,
  1608,5379,12489,33089,81990]]), P [4609,51,2305,133,1033,74,780,2068] (Z [] []), P [51,1033,4609,
  133,2305,2068,780,322] (Z [3021700456550928] []), P [4609,1033,51,2305,133,2068,336,780] (Z
  [3021700456550928,3021700452356688] []), P [4609,1033,51,2305,133,2068,100,780] (Z
  [3021700456550928] []), P [4609,51,1033,133,2305,2068,88,780] (Z [3582863699358288] []), P [4609,
  2305,133,1033,51,1090,2068,780] (Z [] []), P [1033,2305,4609,133,51,2068,208,780] (Z
  [3021700452356688] []), P [51,4609,1033,2305,133,780,2068,194] (Z [3021700456550928] []), P [4609,
  51,1033,2305,133,780,4176,2068] (Z [3582863699358288] []), P [133,1033,4609,2305,51,2068,780,2114]
  (Z [3021700456550928] []), P [133,51,2305,4609,1033,780,4288,2068] (Z [] []), P [4609,1033,2305,51,
  133,2068,780,5184] (Z [3021700456550928] []), P [133,2305,1033,4609,51,2068,3136,780] (Z [] []), P
  [133,1033,51,2305,4609,2068,2240,780] (Z [3021700456550928] []), P [51,4609,1033,2305,133,780,1600,
  2068] (Z [] []), P [4609,133,51,1033,2305,2068,780,2120] (Z [] []), Z [3021700452356688] [], Z []
  [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt0_13 : Strict.chunk 1 zg0 zP0 zq0 19 zc0_13 = true := by decide +kernel
theorem zs0 : StateOK 1 zP0 zq0 := headS zh0
    ((show Cov 1 zg0 zP0 zq0 0 1 from chunkS zt0_0)
    |>.trans (show Cov 1 zg0 zP0 zq0 1 2 from chunkS zt0_1)
    |>.trans (show Cov 1 zg0 zP0 zq0 2 3 from chunkS zt0_2)
    |>.trans (show Cov 1 zg0 zP0 zq0 3 4 from chunkS zt0_3)
    |>.trans (show Cov 1 zg0 zP0 zq0 4 5 from chunkS zt0_4)
    |>.trans (show Cov 1 zg0 zP0 zq0 5 6 from chunkS zt0_5)
    |>.trans (show Cov 1 zg0 zP0 zq0 6 7 from chunkS zt0_6)
    |>.trans (show Cov 1 zg0 zP0 zq0 7 8 from chunkS zt0_7)
    |>.trans (show Cov 1 zg0 zP0 zq0 8 9 from chunkS zt0_8)
    |>.trans (show Cov 1 zg0 zP0 zq0 9 10 from chunkS zt0_9)
    |>.trans (show Cov 1 zg0 zP0 zq0 10 11 from chunkS zt0_10)
    |>.trans (show Cov 1 zg0 zP0 zq0 11 13 from chunkS zt0_11)
    |>.trans (show Cov 1 zg0 zP0 zq0 13 19 from chunkS zt0_12)
    |>.trans (show Cov 1 zg0 zP0 zq0 19 45 from chunkS zt0_13))

def zP1 : List Nat := [51,1033,133,4609,2305,780,1184]
set_option maxRecDepth 100000 in
def zq1 : List Nat := [3088,2178,6160,6176,2192,4226,4240,3074,5136,6146,5122,7168,6272,4232,3584,4480,3076,2184,5376,
  6148,2688,5124,6152,608,84,74,578,352,336,70,104,592,322,100,88,4192,208,1090,1104,4162,2144,2128,
  194,4176,2114,5184,6208,2240,4288,3136,4168,2624,448,1092,200,1600,4416,2116,704,1344,4164,2120]
def zg1 : List Nat := [3315618758599488,3318916488376848,3579565973971728]
set_option maxRecDepth 100000 in
def zh1 : Strict.head zg1 zP1 zq1 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc1_0 : List Cert := [P [1033,4609,51,2305,133,780,4226,1184] (Z [3021700452356688] []), P [133,2305,4609,51,1033,780,
  6146,1184] (Z [2159594215610448,3318916488376848] []), P [1033,2305,51,133,4609,1184,780,6176] (Z
  [3318916488180288,2951307016312848] []), P [2305,51,133,4609,1033,1184,780,6272] (Z
  [3318916488376848,3582863703355968] []), P [51,2305,4609,133,1033,780,3076,1184] (Z
  [3582863703355968] []), P [2305,51,133,1033,4609,780,4480,1184] (Z [3582863703355968] []), P [4609,
  51,133,1033,2305,780,6152,1184] (Z [3582863703355968,3318916488180288] []), P [51,1033,2305,4609,
  133,780,1184,352] (Z [3579565973971728,3582863703355968] []), P [2305,4609,51,133,1033,74,780,1184]
  (Z [3318916488376848] []), P [51,4609,133,1033,2305,1184,336,780] (Z [3579565973971728] []), P
  [1033,4609,51,2305,133,1184,780,100] (Z [3582863703355968,3318916488376848] []), P [1033,2305,133,
  51,4609,2144,780,1184] (Z [3579565973775168,3582863703355968] []), P [133,51,2305,4609,1033,1090,
  1184,780] (Z [3318916488376848] []), P [4609,133,51,2305,1033,2128,1184,780] (Z [3579565973971728]
  []), P [133,1033,4609,51,2305,2240,1184,780] (Z [] []), P [51,133,2305,4609,1033,1184,6208,780] (Z
  [3315618758599488,3579565973971728] []), P [4609,51,1033,2305,133,1184,2116,780] (Z [] []), P [133,
  4609,51,1033,2305,1184,780,4416] (Z [3579565973775168] []), Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt1_0 : Strict.chunk 1 zg1 zP1 zq1 0 zc1_0 = true := by decide +kernel
theorem zs1 : StateOK 1 zP1 zq1 := headS zh1
    (show Cov 1 zg1 zP1 zq1 0 20 from chunkS zt1_0)

def zP2 : List Nat := [51,1033,133,4609,2305,780,7168]
set_option maxRecDepth 100000 in
def zq2 : List Nat := [4232,4480,2184,1664,2688,1408,608,84,74,578,352,336,70,104,592,322,100,88,4192,208,1090,224,1104,
  4162,2144,2128,194,1120,4176,2114,1216,2240,4288,4168,2624,448,1092,200,1600,4416,2116,704,1344,
  4164,2120]
def zg2 : List Nat := [3285905369567808,3021700455567888]
set_option maxRecDepth 100000 in
def zh2 : Strict.head zg2 zP2 zq2 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc2_0 : List Cert := [P [1033,4609,51,133,2305,2688,780,7168] (Z [3582863702307408] []), P [133,51,4609,1033,2305,780,352,
  7168] (Z [3582863703355968,3021700456550928] []), P [51,2305,4609,1033,133,70,780,7168] (Z
  [3038197424947728,3318916488376848] []), P [4609,51,133,1033,2305,2144,780,7168] (Z
  [3021700456550928,3582863703355968] []), P [51,1033,4609,2305,133,780,7168,194] (Z
  [3021700455567888,3318916488376848] []), P [133,2305,1033,4609,51,780,2240,7168] (Z
  [3021700452422208] []), P [51,1033,133,2305,4609,2624,7168,780] (Z [] []), Z [3566349554319888] [],
  Z [] []]
set_option maxRecDepth 100000 in
def zt2_0 : Strict.chunk 1 zg2 zP2 zq2 0 zc2_0 = true := by decide +kernel
theorem zs2 : StateOK 1 zP2 zq2 := headS zh2
    (show Cov 1 zg2 zP2 zq2 0 9 from chunkS zt2_0)

def zP3 : List Nat := [51,1033,133,4609,2305,780,4232]
set_option maxRecDepth 100000 in
def zq3 : List Nat := [3584,3076,1664,5376,6148,2688,1408,5124,608,84,74,578,352,336,70,104,592,322,100,88,4192,208,1090,
  224,1104,4162,2144,2128,194,1120,4176,2114,1216,5184,6208,2240,3136,2624,448,1092,1600,4416,2116,
  704,1344,4164,2120]
def zg3 : List Nat := [2175009121712448]
set_option maxRecDepth 100000 in
def zh3 : Strict.head zg3 zP3 zq3 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc3_0 : List Cert := [P [51,4609,2305,133,1033,780,3076,4232] (Z [3315618754667328] []), P [51,2305,4609,133,1033,4232,
  780,5124] (Z [3582863702307408] []), P [51,2305,4609,1033,133,780,4232,1408] (Z [3582863702307408]
  []), P [1033,51,2305,4609,133,780,4232,2688] (Z [3582863702307408] []), P [2305,4609,51,1033,133,84,
  4232,780] (Z [3582863699358288] []), P [4609,51,2305,1033,133,780,104,4232] (Z [3582863703355968,
  2175009125841168] []), P [2305,4609,133,51,1033,780,336,4232] (Z [2175009125841168,
  2175009121646928] []), P [2305,51,4609,1033,133,780,4232,208] (Z [3582863699358288] []), P [2305,
  4609,133,51,1033,780,4232,1120] (Z [2175009125644608] []), P [51,133,4609,2305,1033,2128,780,4232]
  (Z [2175009121646928] []), P [133,1033,51,2305,4609,5184,4232,780] (Z [] []), P [4609,51,133,1033,
  2305,4232,2240,780] (Z [] []), Z [2175009121646928] [], Z [] [], P [133,51,2305,1033,4609,4416,4232,
  780] (Z [] []), Z [] [], P [133,4609,2305,1033,51,780,4232,4164] (Z [] []), Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt3_0 : Strict.chunk 1 zg3 zP3 zq3 0 zc3_0 = true := by decide +kernel
theorem zs3 : StateOK 1 zP3 zq3 := headS zh3
    (show Cov 1 zg3 zP3 zq3 0 19 from chunkS zt3_0)

def zP4 : List Nat := [51,1033,133,4609,2305,780,608]
set_option maxRecDepth 100000 in
def zq4 : List Nat := [84,74,336,70,322,88,208,1090,1104,4162,2128,194,4176,2114,1216,5184,6208,2240,4288,3136,4168,448,
  1092,200,4416,2116,1344,4164,2120]
def zg4 : List Nat := [3561952581331008,3566349554319888]
set_option maxRecDepth 100000 in
def zh4 : Strict.head zg4 zP4 zq4 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc4_0 : List Cert := [P [51,2305,133,1033,4609,780,70,608] (Z [3566349554319888,2175009121646928] []), P [133,1033,2305,
  4609,51,608,194,780] (Z [3566349554319888] []), P [4609,1033,2305,133,51,608,780,4176] (Z
  [3561952581527568,3579565973971728] []), Z [3566349554123328] [], Z [3566349554123328] [], Z
  [3566349554319888] [], P [133,1033,4609,2305,51,608,2120,780] (Z [] [])]
set_option maxRecDepth 100000 in
def zt4_0 : Strict.chunk 1 zg4 zP4 zq4 0 zc4_0 = true := by decide +kernel
theorem zs4 : StateOK 1 zP4 zq4 := headS zh4
    (show Cov 1 zg4 zP4 zq4 0 7 from chunkS zt4_0)

def zP5 : List Nat := [51,1033,133,4609,2305,780,4192]
set_option maxRecDepth 100000 in
def zq5 : List Nat := [208,1090,1104,2128,194,2114,1216,2240,3136,2624,448,1092,200,1600,2116,704,1344,2120]
def zg5 : List Nat := [3579565973971728,3566349554123328]
set_option maxRecDepth 100000 in
def zh5 : Strict.head zg5 zP5 zq5 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc5_0 : List Cert := [Z [3579565973971728,3318916484182608] [], Z [3566349554319888] [], Z [3566349554123328] [], Z [] []]
set_option maxRecDepth 100000 in
def zt5_0 : Strict.chunk 1 zg5 zP5 zq5 0 zc5_0 = true := by decide +kernel
theorem zs5 : StateOK 1 zP5 zq5 := headS zh5
    (show Cov 1 zg5 zP5 zq5 0 4 from chunkS zt5_0)

def zP6 : List Nat := [51,1033,133,4609,2305,780,1216]
set_option maxRecDepth 100000 in
def zq6 : List Nat := [6208,4168,2624,4416,2116,4164,2120]
def zg6 : List Nat := [3315618754601808,3579565973775168]
set_option maxRecDepth 100000 in
def zh6 : Strict.head zg6 zP6 zq6 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc6_0 : List Cert := [Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt6_0 : Strict.chunk 1 zg6 zP6 zq6 0 zc6_0 = true := by decide +kernel
theorem zs6 : StateOK 1 zP6 zq6 := headS zh6
    (show Cov 1 zg6 zP6 zq6 0 3 from chunkS zt6_0)

def zP7 : List Nat := [51,1033,133,4609,2305,780,4168]
set_option maxRecDepth 100000 in
def zq7 : List Nat := [2624,448,1092,1600,2116,704,1344]
def zg7 : List Nat := [3512470263314448]
set_option maxRecDepth 100000 in
def zh7 : Strict.head zg7 zP7 zq7 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc7_0 : List Cert := [Z [] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt7_0 : Strict.chunk 1 zg7 zP7 zq7 0 zc7_0 = true := by decide +kernel
theorem zs7 : StateOK 1 zP7 zq7 := headS zh7
    (show Cov 1 zg7 zP7 zq7 0 4 from chunkS zt7_0)

def zP8 : List Nat := [51,1033,133,4609,2305,836,2054]
set_option maxRecDepth 100000 in
def zq8 : List Nat := [2592,4354,4132,4116,4368,4384,2576,386,672,400,642,416,656,152,168,4106,1184,1154,3104,4120,4136,
  3088,1168,138,2088,5136,5152,2072,5122,4240,2192,4226,2208,4256,6176,6160,1312,280,536,1282,1568,
  1538,296,522,552,1296,1552,266,1044,1060,28,44,3200,4232,6152,7168,2184,5248,4108,1408,648,2568,
  5376,5124,392,1664,4360,3584,2688,4480,6272,1090,104,1104,74,1120,88,194,4192,224,208,2128,4162,
  2144,4176,5184,2120,200,1216,4168,3136,2240,4288,6208]
def zg8 : List Nat := [3575167122186768,3575167121203728]
set_option maxRecDepth 100000 in
def zh8 : Strict.head zg8 zP8 zq8 46 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_0 : List Cert := [P [133,1033,51,4609,2305,836,2576,2054] (Z [2167312544278848,3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_0 : Strict.chunk 1 zg8 zP8 zq8 0 zc8_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_1 : List Cert := [P [133,1033,51,2305,4609,836,4354,2054] (Z [3575167122186768,3582863702569488] [[2456060225529603,
  2132,16534,816,36881,73749,99331,716,16709,82443,65930,13387,69668,32870]])]
set_option maxRecDepth 100000 in
def zt8_1 : Strict.chunk 1 zg8 zP8 zq8 1 zc8_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_2 : List Cert := [P [2305,1033,51,4609,133,836,2054,4116] (Z [3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_2 : Strict.chunk 1 zg8 zP8 zq8 2 zc8_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_3 : List Cert := [P [1033,2305,51,4609,133,836,4384,2054] (Z [3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_3 : Strict.chunk 1 zg8 zP8 zq8 3 zc8_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_4 : List Cert := [P [1033,4609,2305,51,133,386,2054,836] (Z [3582863702569488,3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_4 : Strict.chunk 1 zg8 zP8 zq8 4 zc8_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_5 : List Cert := [P [51,1033,133,2305,4609,836,2054,656] (Z [3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_5 : Strict.chunk 1 zg8 zP8 zq8 5 zc8_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_6 : List Cert := [P [51,2305,133,1033,4609,836,2054,416] (Z [3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_6 : Strict.chunk 1 zg8 zP8 zq8 6 zc8_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_7 : List Cert := [P [2305,1033,4609,51,133,2054,836,642] (Z [3575167122186768,3582863702569488] [[2456060225529603,
  36885,16539,73747,817,2134,35844,24838,8836,33152,49672,32871,13388,10272]])]
set_option maxRecDepth 100000 in
def zt8_7 : Strict.chunk 1 zg8 zP8 zq8 7 zc8_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_8 : List Cert := [P [4609,1033,2305,51,133,836,1168,2054] (Z [] [])]
set_option maxRecDepth 100000 in
def zt8_8 : Strict.chunk 1 zg8 zP8 zq8 8 zc8_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_9 : List Cert := [P [133,1033,2305,4609,51,2054,5122,836] (Z [3582863702569488] [])]
set_option maxRecDepth 100000 in
def zt8_9 : Strict.chunk 1 zg8 zP8 zq8 9 zc8_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_10 : List Cert := [P [1033,4609,2305,133,51,2054,138,836] (Z [3582863702569488] [])]
set_option maxRecDepth 100000 in
def zt8_10 : Strict.chunk 1 zg8 zP8 zq8 10 zc8_10 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_11 : List Cert := [P [1033,4609,133,2305,51,2054,836,2088] (Z [] [])]
set_option maxRecDepth 100000 in
def zt8_11 : Strict.chunk 1 zg8 zP8 zq8 11 zc8_11 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_12 : List Cert := [P [4609,1033,2305,133,51,2054,5136,836] (Z [] [[2456060225529603,73750,16533,36889,2128,820,99338,
  43012,16966,458,66187,32867,82176,13387]])]
set_option maxRecDepth 100000 in
def zt8_12 : Strict.chunk 1 zg8 zP8 zq8 12 zc8_12 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_13 : List Cert := [P [4609,1033,51,133,2305,2054,4256,836] (Z [3575167122186768] []), P [1033,51,4609,133,2305,2054,
  2208,836] (Z [3575167122186768] []), P [1033,4609,51,133,2305,836,2054,4226] (Z [3582863702569488,
  3575167122186768] []), P [1033,4609,51,133,2305,2054,836,6160] (Z [3575167122186768] [])]
set_option maxRecDepth 100000 in
def zt8_13 : Strict.chunk 1 zg8 zP8 zq8 13 zc8_13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_14 : List Cert := [P [51,133,1033,4609,2305,2054,296,836] (Z [] []), P [51,2305,1033,133,4609,2054,836,1552] (Z []
  []), P [51,4609,133,2305,1033,2054,266,836] (Z [3582863702569488] []), P [51,133,4609,2305,1033,
  2054,522,836] (Z [3582863702569488] [])]
set_option maxRecDepth 100000 in
def zt8_14 : Strict.chunk 1 zg8 zP8 zq8 17 zc8_14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc8_15 : List Cert := [P [51,2305,4609,133,1033,2054,836,28] (Z [] []), P [4609,133,2305,51,1033,836,2184,2054] (Z
  [3582863702569488] []), P [51,4609,1033,133,2305,836,5248,2054] (Z [3582863702569488] []), P [51,
  4609,2305,1033,133,2054,7168,836] (Z [3582863702569488] []), P [51,4609,133,2305,1033,2054,836,
  5124] (Z [3582863702569488] []), P [51,1033,4609,2305,133,392,2054,836] (Z [3582863702569488] []),
  P [4609,51,2305,1033,133,1664,2054,836] (Z [3582863702569488] []), P [4609,133,51,1033,2305,2054,
  3584,836] (Z [3582863702569488] []), P [51,133,1033,4609,2305,4360,2054,836] (Z [3582863702569488]
  []), P [1033,4609,51,2305,133,2688,836,2054] (Z [3575167121203728,3582863702569488] []), P [4609,51,
  1033,2305,133,2054,4480,836] (Z [3582863702569488,3575167122186768] []), P [4609,51,1033,2305,133,
  2054,6272,836] (Z [3582863702569488,3575167121203728] []), P [4609,133,2305,1033,51,74,836,2054] (Z
  [3582863702569488] []), P [4609,51,1033,2305,133,2054,836,1120] (Z [] []), Z [3575167121203728] [],
  P [133,51,1033,2305,4609,4176,2054,836] (Z [3575167122186768] []), Z [3575167122186768] [], P [51,
  2305,1033,133,4609,836,2144,2054] (Z [3575167122186768] []), P [51,2305,133,1033,4609,2054,4162,
  836] (Z [3575167122186768] []), Z [] [], Z [] [], Z [] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt8_15 : Strict.chunk 1 zg8 zP8 zq8 21 zc8_15 = true := by decide +kernel
theorem zs8 : StateOK 1 zP8 zq8 := headS zh8
    ((show Cov 1 zg8 zP8 zq8 0 1 from chunkS zt8_0)
    |>.trans (show Cov 1 zg8 zP8 zq8 1 2 from chunkS zt8_1)
    |>.trans (show Cov 1 zg8 zP8 zq8 2 3 from chunkS zt8_2)
    |>.trans (show Cov 1 zg8 zP8 zq8 3 4 from chunkS zt8_3)
    |>.trans (show Cov 1 zg8 zP8 zq8 4 5 from chunkS zt8_4)
    |>.trans (show Cov 1 zg8 zP8 zq8 5 6 from chunkS zt8_5)
    |>.trans (show Cov 1 zg8 zP8 zq8 6 7 from chunkS zt8_6)
    |>.trans (show Cov 1 zg8 zP8 zq8 7 8 from chunkS zt8_7)
    |>.trans (show Cov 1 zg8 zP8 zq8 8 9 from chunkS zt8_8)
    |>.trans (show Cov 1 zg8 zP8 zq8 9 10 from chunkS zt8_9)
    |>.trans (show Cov 1 zg8 zP8 zq8 10 11 from chunkS zt8_10)
    |>.trans (show Cov 1 zg8 zP8 zq8 11 12 from chunkS zt8_11)
    |>.trans (show Cov 1 zg8 zP8 zq8 12 13 from chunkS zt8_12)
    |>.trans (show Cov 1 zg8 zP8 zq8 13 17 from chunkS zt8_13)
    |>.trans (show Cov 1 zg8 zP8 zq8 17 21 from chunkS zt8_14)
    |>.trans (show Cov 1 zg8 zP8 zq8 21 46 from chunkS zt8_15))

def zP9 : List Nat := [51,1033,133,4609,2305,836,152]
set_option maxRecDepth 100000 in
def zq9 : List Nat := [4106,1184,1154,3104,3074,4136,3088,2088,5136,2058,5152,5122,4226,2208,2178,4256,6176,6160,6146,
  1312,1282,1568,1538,296,522,552,1296,1552,266,1044,14,1060,1030,44,3200,6152,7168,5248,4108,3076,
  1408,2568,5376,5124,2060,1664,4360,3584,2688,4480,6148,6272,1090,104,1104,74,1120,194,4192,224,2128,
  4162,2144,4176,2114,5184,2120,1216,4168,3136,2240,4288,6208]
def zg9 : List Nat := [3318916484182608,3318916488376848]
set_option maxRecDepth 100000 in
def zh9 : Strict.head zg9 zP9 zq9 35 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc9_0 : List Cert := [P [1033,4609,133,2305,51,2088,836,152] (Z [3512470262331408] [[2456060225529603,16539,73751,2138,
  36885,816,68614,43012,98370,18949,49415,33414,13376,2444],[2014666458577968,16536,73753,2128,36883,
  828,71688,35850,98369,18949,49414,33417,13381,2439],[2627865576311883,16529,73749,2134,36883,823,
  71687,99329,43010,18948,49419,33408,13385,2437],[1414706735778108,16529,73749,2128,36889,826,35845,
  66688,71682,98369,8354,33415,13384,2435],[2165098259500128,16529,73749,2135,36883,822,68614,1186,
  34048,43009,98370,33415,13380,2437]])]
set_option maxRecDepth 100000 in
def zt9_0 : Strict.chunk 1 zg9 zP9 zq9 0 zc9_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc9_1 : List Cert := [P [2305,4609,1033,133,51,152,836,1154] (Z [3318916488376848] [[2456060225529603,36889,73746,16533,
  2138,817,68619,98374,43012,20747,4258,2435,13376,18470],[2627865576311883,36883,73751,16532,2139,
  821,99333,3585,1186,69761,41088,2441,13385,18476],[3420070765507338,36888,73745,16530,2135,821,
  99337,3586,17667,57348,86021,2441,13387,18465],[1414706735778108,36890,73746,16540,2128,822,17665,
  1191,99332,71683,43009,2441,13384,18474],[2165098259500128,36880,73746,16532,2135,822,17666,1191,
  68617,98369,43013,2442,13380,18465],[2841641517888108,36886,73753,16535,2133,820,99332,3587,17670,
  1193,43018,2443,13377,18465]])]
set_option maxRecDepth 100000 in
def zt9_1 : Strict.chunk 1 zg9 zP9 zq9 1 zc9_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc9_2 : List Cert := [P [1033,2305,51,133,4609,152,5122,836] (Z [] [])]
set_option maxRecDepth 100000 in
def zt9_2 : Strict.chunk 1 zg9 zP9 zq9 2 zc9_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc9_3 : List Cert := [P [133,1033,2305,51,4609,5136,152,836] (Z [2167312540281168,2167312544475408] []), P [1033,51,4609,
  133,2305,152,2208,836] (Z [] []), P [4609,1033,51,2305,133,152,836,6146] (Z [3318916488376848] []),
  P [1033,2305,133,51,4609,6160,836,152] (Z [3582863699358288,3318916488376848] [])]
set_option maxRecDepth 100000 in
def zt9_3 : Strict.chunk 1 zg9 zP9 zq9 3 zc9_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc9_4 : List Cert := [P [2305,51,4609,133,1033,152,836,1538] (Z [] []), P [51,2305,133,1033,4609,522,836,152] (Z [] [])]
set_option maxRecDepth 100000 in
def zt9_4 : Strict.chunk 1 zg9 zP9 zq9 7 zc9_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc9_5 : List Cert := [P [2305,51,4609,1033,133,152,1552,836] (Z [3582863699358288] []), P [4609,51,2305,1033,133,1044,152,
  836] (Z [3318916484182608,3582863699358288] []), P [4609,2305,51,133,1033,44,836,152] (Z
  [3318916488376848] [[2627865576311883,73749,36883,818,2138,16529,99329,1189,3588,71686,43010,710,
  13383,2441]]), P [51,4609,2305,1033,133,152,836,1030] (Z [3318916488376848] []), P [4609,51,2305,
  133,1033,836,152,5248] (Z [3582863699358288] []), P [51,4609,1033,2305,133,6152,836,152] (Z
  [3318916484182608,3318916488376848] []), P [4609,51,1033,2305,133,152,836,7168] (Z
  [3582863699358288,3318916488376848] []), P [2305,4609,51,133,1033,2060,152,836] (Z
  [3582863699358288] []), P [2305,51,1033,4609,133,836,5124,152] (Z [3582863699358288] []), P [51,
  4609,1033,2305,133,152,1664,836] (Z [3582863699358288] []), P [51,2305,133,4609,1033,4360,152,836]
  (Z [3582863699358288] []), P [133,51,2305,4609,1033,3584,152,836] (Z [3582863699358288] []), P [51,
  2305,1033,4609,133,4480,152,836] (Z [3582863699358288] [[2456060225529603,817,36889,16533,73751,
  2134,17670,1668,99329,3107,43012,71691,2439,13376],[2627865576311883,821,36883,16529,73751,2134,
  17671,1190,99329,3588,43010,71685,2441,13385]]), P [2305,1033,4609,51,133,152,836,6148] (Z
  [3318916484182608,3318916488376848] []), P [51,2305,1033,4609,133,6272,836,152] (Z
  [3318916484182608,3582863699358288] []), P [51,1033,2305,133,4609,152,836,1120] (Z
  [3318916488376848] []), P [1033,2305,4609,133,51,74,836,152] (Z [3318916488376848] []), Z
  [3318916484182608,3582863699358288] [], Z [3318916488376848] [], Z [] [], Z [] [], Z [] [], Z []
  [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt9_5 : Strict.chunk 1 zg9 zP9 zq9 9 zc9_5 = true := by decide +kernel
theorem zs9 : StateOK 1 zP9 zq9 := headS zh9
    ((show Cov 1 zg9 zP9 zq9 0 1 from chunkS zt9_0)
    |>.trans (show Cov 1 zg9 zP9 zq9 1 2 from chunkS zt9_1)
    |>.trans (show Cov 1 zg9 zP9 zq9 2 3 from chunkS zt9_2)
    |>.trans (show Cov 1 zg9 zP9 zq9 3 7 from chunkS zt9_3)
    |>.trans (show Cov 1 zg9 zP9 zq9 7 9 from chunkS zt9_4)
    |>.trans (show Cov 1 zg9 zP9 zq9 9 35 from chunkS zt9_5))

def zP10 : List Nat := [51,1033,133,4609,2305,836,4240]
set_option maxRecDepth 100000 in
def zq10 : List Nat := [2208,2178,6176,6146,1312,280,536,1282,1568,1538,296,522,552,1296,1552,266,1044,14,1060,28,1030,44,
  3200,6152,7168,2184,4108,3076,1408,648,2568,5376,5124,2060,392,1664,4360,3584,2688,6148,1090,104,
  1104,74,1120,88,194,4192,224,2128,4162,2144,2114,5184,2120,200,1216,4168,3136,2240,6208]
def zg10 : List Nat := [3575167117992528,2167312540281168,3575167122186768]
set_option maxRecDepth 100000 in
def zh10 : Strict.head zg10 zP10 zq10 18 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc10_0 : List Cert := [P [4609,1033,51,2305,133,2178,4240,836] (Z [3575167122186768,3318916488180288] []), P [133,1033,51,
  2305,4609,266,836,4240] (Z [2175009125841168] []), P [4609,1033,2305,51,133,1296,836,4240] (Z
  [2175009125841168,3582863699358288] []), P [1033,2305,51,4609,133,836,1552,4240] (Z
  [3582863699358288] []), P [1033,133,51,4609,2305,522,836,4240] (Z [] []), P [1033,51,4609,2305,133,
  836,2184,4240] (Z [3582863699358288] []), P [1033,51,133,2305,4609,5124,4240,836] (Z
  [3582863699358288] []), P [51,4609,133,1033,2305,4240,836,2060] (Z [3582863699358288] []), P [1033,
  2305,51,4609,133,836,392,4240] (Z [3582863699358288] []), P [133,1033,2305,4609,51,6148,836,4240]
  (Z [3582863699358288,3575167122186768] []), P [133,1033,51,4609,2305,836,4240,104] (Z
  [2175009125841168] []), P [4609,51,133,1033,2305,836,88,4240] (Z [2175009125841168,
  3582863699358288] []), Z [3575167122186768] [], Z [3575167122186768,2175009121646928] [], P [133,
  2305,51,4609,1033,4240,836,2114] (Z [3575167122186768,2167312544475408] []), Z [] [], Z [] [], Z []
  []]
set_option maxRecDepth 100000 in
def zt10_0 : Strict.chunk 1 zg10 zP10 zq10 0 zc10_0 = true := by decide +kernel
theorem zs10 : StateOK 1 zP10 zq10 := headS zh10
    (show Cov 1 zg10 zP10 zq10 0 18 from chunkS zt10_0)

def zP11 : List Nat := [51,1033,133,4609,2305,836,1312]
set_option maxRecDepth 100000 in
def zq11 : List Nat := [280,536,1538,522,552,1552,266,1044,14,28,1030,44,3200,4232,6152,7168,2184,5248,4108,3076,648,2568,
  5124,2060,392,1664,4360,3584,2688,4480,6148,6272,1090,104,1104,74,88,194,4192,224,208,2128,4162,
  2144,4176,2114,5184,2120,200,1216,4168,3136,2240,4288,6208]
def zg11 : List Nat := [2175009125644608,2175009125841168]
set_option maxRecDepth 100000 in
def zh11 : Strict.head zg11 zP11 zq11 29 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc11_0 : List Cert := [P [133,51,1033,4609,2305,1312,266,836] (Z [2167312540281168,3575167117992528] [[3420070765507338,
  2139,822,16535,73746,36885,17440,1672,68609,98374,43020,20994,4265,13383]]), P [51,4609,1033,2305,
  133,836,1312,14] (Z [] []), P [51,1033,4609,133,2305,1312,836,1044] (Z [] []), P [51,2305,4609,133,
  1033,1312,44,836] (Z [3582863703355968,3504773681752128] []), P [51,133,4609,1033,2305,1312,836,
  7168] (Z [3582863703355968] []), P [51,133,4609,2305,1033,1312,836,4232] (Z [2175009125841168,
  2175009125644608] []), P [133,51,1033,4609,2305,1312,836,2184] (Z [3582863703355968] []), P [133,51,
  4609,2305,1033,1312,5248,836] (Z [2175009125644608,3582863703355968] []), P [51,1033,133,4609,2305,
  1312,836,648] (Z [3582863703355968] []), Z [3582863703355968] [], P [51,133,4609,2305,1033,1312,
  2060,836] (Z [3582863703355968] []), P [2305,51,4609,133,1033,1312,1664,836] (Z [3582863703355968]
  []), P [133,4609,51,1033,2305,1312,4360,836] (Z [3582863703355968] []), P [1033,133,2305,51,4609,
  1312,836,6148] (Z [3582863703355968] []), P [51,1033,4609,2305,133,4480,836,1312] (Z
  [2175009125841168,2175009125644608] []), P [51,4609,2305,1033,133,6272,836,1312] (Z
  [2175009125644608,2175009125841168] []), P [1033,133,2305,51,4609,1104,836,1312] (Z
  [2175009125841168] []), P [51,1033,4609,2305,133,1312,836,104] (Z [2175009125644608,
  2175009125841168] []), Z [2175009125841168] [], P [133,51,4609,2305,1033,1312,4176,836] (Z [] []),
  P [51,133,2305,1033,4609,224,1312,836] (Z [3582863703355968] []), Z [2175009125841168] [], Z
  [2175009125841168] [], Z [] [], Z [] [], Z [] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt11_0 : Strict.chunk 1 zg11 zP11 zq11 0 zc11_0 = true := by decide +kernel
theorem zs11 : StateOK 1 zP11 zq11 := headS zh11
    (show Cov 1 zg11 zP11 zq11 0 29 from chunkS zt11_0)

def zP12 : List Nat := [51,1033,133,4609,2305,836,3200]
set_option maxRecDepth 100000 in
def zq12 : List Nat := [4232,6152,4108,648,2568,5376,5124,2060,392,4360,4480,6148,1090,104,1104,74,1120,88,194,4192,224,
  208,2128,4162,2144,4176,2114,5184,2120,200,4168,4288,6208]
def zg12 : List Nat := [3512470259185728]
set_option maxRecDepth 100000 in
def zh12 : Strict.head zg12 zP12 zq12 14 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc12_0 : List Cert := [P [2305,51,1033,4609,133,6152,836,3200] (Z [2167312543230288] []), P [133,51,1033,4609,2305,4360,
  836,3200] (Z [3582863702307408] []), P [51,133,4609,2305,1033,2568,836,3200] (Z [3582863702307408]
  []), P [2305,133,51,1033,4609,5124,3200,836] (Z [3582863702307408] []), P [4609,2305,133,51,1033,
  3200,392,836] (Z [3582863702307408] []), P [1033,51,133,2305,4609,3200,836,6148] (Z
  [3582863699423808] []), P [2305,51,133,4609,1033,1120,3200,836] (Z [3512470263117888,
  3512470263314448] []), Z [3512470259120208,3512470263314448] [], P [2305,133,1033,4609,51,3200,836,
  2144] (Z [3582863703355968] []), Z [3512470263314448] [], Z [3512470262331408] [], Z [] [], Z []
  [], Z [] []]
set_option maxRecDepth 100000 in
def zt12_0 : Strict.chunk 1 zg12 zP12 zq12 0 zc12_0 = true := by decide +kernel
theorem zs12 : StateOK 1 zP12 zq12 := headS zh12
    (show Cov 1 zg12 zP12 zq12 0 14 from chunkS zt12_0)

def zP13 : List Nat := [51,1033,133,4609,2305,836,4108]
set_option maxRecDepth 100000 in
def zq13 : List Nat := [3076,1408,648,2568,5376,392,1664,3584,2688,4480,6272,1090,104,1104,74,1120,88,194,4192,224,208,
  2128,4162,2144,4176,2114,5184,2120,200,1216,3136,2240,4288,6208]
def zg13 : List Nat := [3582863702307408]
set_option maxRecDepth 100000 in
def zh13 : Strict.head zg13 zP13 zq13 24 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc13_0 : List Cert := [P [51,4609,2305,1033,133,4108,3076,836] (Z [3311219902882368] []), P [51,4609,2305,1033,133,4108,
  1408,836] (Z [3582863702307408] []), P [2305,51,133,1033,4609,4108,648,836] (Z [3582863699423808]
  []), P [2305,133,51,1033,4609,836,2568,4108] (Z [3582863699423808] []), P [2305,51,1033,133,4609,
  5376,4108,836] (Z [3582863699423808] []), P [4609,51,2305,1033,133,392,4108,836] (Z
  [3582863699423808] []), P [51,2305,4609,133,1033,836,1664,4108] (Z [2167312540346688] []), P [1033,
  51,2305,4609,133,4108,836,3584] (Z [3582863699423808] []), P [51,2305,4609,133,1033,4108,836,2688]
  (Z [3582863699423808] []), P [2305,1033,4609,133,51,836,4480,4108] (Z [3582863699423808] []), P [51,
  2305,1033,4609,133,4108,836,6272] (Z [3582863702307408] []), P [1033,2305,51,4609,133,836,4108,
  1104] (Z [3582863699358288] []), P [133,51,2305,4609,1033,74,4108,836] (Z [3582863702569488] []), Z
  [3582863699358288] [], P [1033,51,4609,2305,133,4108,836,4162] (Z [3582863702569488] []), Z [] [],
  Z [] [], Z [] [], Z [] [], Z [] [], Z [] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt13_0 : Strict.chunk 1 zg13 zP13 zq13 0 zc13_0 = true := by decide +kernel
theorem zs13 : StateOK 1 zP13 zq13 := headS zh13
    (show Cov 1 zg13 zP13 zq13 0 24 from chunkS zt13_0)

def zP14 : List Nat := [51,1033,133,4609,2305,836,2688]
set_option maxRecDepth 100000 in
def zq14 : List Nat := [4480,6148,1090,104,1104,74,1120,88,194,4192,224,208,2128,4162,2144,4176,2114,5184,2120,200,1216,
  4168,3136,4288,6208]
def zg14 : List Nat := [3512470259185728,3575167117992528]
set_option maxRecDepth 100000 in
def zh14 : Strict.head zg14 zP14 zq14 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc14_0 : List Cert := [P [1033,133,4609,51,2305,6148,836,2688] (Z [3575167121990208,2167312540281168] []), P [133,51,1033,
  2305,4609,1104,836,2688] (Z [3512470259120208,3512470263314448] []), P [51,133,2305,4609,1033,2688,
  2128,836] (Z [3575167117992528] []), Z [3512470259120208,3504773681948688] [], Z [3512470262331408]
  [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt14_0 : Strict.chunk 1 zg14 zP14 zq14 0 zc14_0 = true := by decide +kernel
theorem zs14 : StateOK 1 zP14 zq14 := headS zh14
    (show Cov 1 zg14 zP14 zq14 0 7 from chunkS zt14_0)

def zP15 : List Nat := [51,1033,133,4609,2305,836,6272]
set_option maxRecDepth 100000 in
def zq15 : List Nat := [1090,104,1104,74,1120,88,194,4192,224,208,2128,4162,2144,4176,2114,5184,2120,200,1216,4168,3136]
def zg15 : List Nat := [3582863699358288,2184908756854848]
set_option maxRecDepth 100000 in
def zh15 : Strict.head zg15 zP15 zq15 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc15_0 : List Cert := [P [1033,4609,51,2305,133,1104,836,6272] (Z [2192605334222928] []), Z [3575167121990208,
  3311219907011088] [], Z [2175009121646928] []]
set_option maxRecDepth 100000 in
def zt15_0 : Strict.chunk 1 zg15 zP15 zq15 0 zc15_0 = true := by decide +kernel
theorem zs15 : StateOK 1 zP15 zq15 := headS zh15
    (show Cov 1 zg15 zP15 zq15 0 3 from chunkS zt15_0)

def zP16 : List Nat := [51,1033,133,4609,2305,836,1090]
set_option maxRecDepth 100000 in
def zq16 : List Nat := [104,88,4192,224,208,2128,2144,4176,2120,200,4168,2240,4288,6208]
def zg16 : List Nat := [3230926834579728]
set_option maxRecDepth 100000 in
def zh16 : Strict.head zg16 zP16 zq16 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc16_0 : List Cert := [Z [2184908756854848] [], Z [3318916488376848] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt16_0 : Strict.chunk 1 zg16 zP16 zq16 0 zc16_0 = true := by decide +kernel
theorem zs16 : StateOK 1 zP16 zq16 := headS zh16
    (show Cov 1 zg16 zP16 zq16 0 4 from chunkS zt16_0)

def zP17 : List Nat := [51,1033,133,4609,2305,836,194]
set_option maxRecDepth 100000 in
def zq17 : List Nat := [4192,2128,2144,4176,5184,2120,4168,3136,6208]
def zg17 : List Nat := [3575167121203728,3311219906028048]
set_option maxRecDepth 100000 in
def zh17 : Strict.head zg17 zP17 zq17 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc17_0 : List Cert := [Z [2167312544278848] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt17_0 : Strict.chunk 1 zg17 zP17 zq17 0 zc17_0 = true := by decide +kernel
theorem zs17 : StateOK 1 zP17 zq17 := headS zh17
    (show Cov 1 zg17 zP17 zq17 0 3 from chunkS zt17_0)

def zP18 : List Nat := [51,1033,133,4609,2305,836,5184]
set_option maxRecDepth 100000 in
def zq18 : List Nat := [2120,200,2240]
def zg18 : List Nat := [3512470263117888]
set_option maxRecDepth 100000 in
def zh18 : Strict.head zg18 zP18 zq18 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc18_0 : List Cert := [Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt18_0 : Strict.chunk 1 zg18 zP18 zq18 0 zc18_0 = true := by decide +kernel
theorem zs18 : StateOK 1 zP18 zq18 := headS zh18
    (show Cov 1 zg18 zP18 zq18 0 2 from chunkS zt18_0)

def zP19 : List Nat := [51,1033,133,4609,2305,836,2240]
set_option maxRecDepth 100000 in
def zq19 : List Nat := []
def zg19 : List Nat := []
set_option maxRecDepth 100000 in
def zh19 : Strict.head zg19 zP19 zq19 0 = true := by decide +kernel
theorem zs19 : StateOK 1 zP19 zq19 := headS zh19
    (fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _))

def zP20 : List Nat := [2081,577,385,21,1027,2578,356]
set_option maxRecDepth 100000 in
def zq20 : List Nat := [1104,1568,3076,1540,1072,3136,176,2240,1664,194,2180,3328,672,1296,1792,208,162,134,1168,3200,644,
  1156,1184,1216,140,5376,168,1160,5248,4228,200,4256,1288,4288,5152,1096,5124,1064,5184,1036,88,4130,
  524,1544,4162,6148,42,5632,4144,3080,2060,4176,552,5136,2120,4102,74,4612,56,7168,1048,6208,14,4640,
  6400,152,4354,2184,4368,138,4864,2312,4226,776,4240,648,6272,266,4736,280,4168,4108,4136,5128,6152,
  4106,4616,4120,4232,4360]
def zg20 : List Nat := [3491093913353088,940226939111808]
set_option maxRecDepth 100000 in
def zh20 : Strict.head zg20 zP20 zq20 13 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc20_0 : List Cert := [P [577,1027,385,2081,21,176,2578,356] (Z [1049588913193488] [[1414706735778108,9233,16437,6160,
  33302,347,69890,66595,67656,90121,50186,2819,41248,5703],[2165098259500128,9232,16433,6162,33305,
  347,4485,1194,2247,24707,50183,2816,41254,5704]])]
set_option maxRecDepth 100000 in
def zt20_0 : Strict.chunk 1 zg20 zP20 zq20 0 zc20_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc20_1 : List Cert := [P [1027,385,577,2081,21,1168,2578,356] (Z [3547816754688528,1049588913193488] []), P [385,577,1027,
  21,2081,356,2578,134] (Z [1049588913193488,1014541964329488] [])]
set_option maxRecDepth 100000 in
def zt20_1 : Strict.chunk 1 zg20 zP20 zq20 1 zc20_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc20_2 : List Cert := [P [1027,385,577,21,2081,356,2578,3080] (Z [3582520039388688] []), P [577,2081,385,1027,21,2578,4226,
  356] (Z [3459855820600848,3582520039388688] []), P [2081,1027,21,577,385,356,2578,5248] (Z
  [3420931439868288] []), P [385,577,1027,21,2081,356,2578,4736] (Z [3459718398555408] []), P [385,
  1027,577,2081,21,2578,356,56] (Z [3421000125725568] []), P [385,21,577,2081,1027,2578,356,4864] (Z
  [3459718398555408] []), Z [3491093913353088] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt20_2 : Strict.chunk 1 zg20 zP20 zq20 3 zc20_2 = true := by decide +kernel
theorem zs20 : StateOK 1 zP20 zq20 := headS zh20
    ((show Cov 1 zg20 zP20 zq20 0 1 from chunkS zt20_0)
    |>.trans (show Cov 1 zg20 zP20 zq20 1 3 from chunkS zt20_1)
    |>.trans (show Cov 1 zg20 zP20 zq20 3 13 from chunkS zt20_2))

def zP21 : List Nat := [2081,577,385,21,1027,2578,1124]
set_option maxRecDepth 100000 in
def zq21 : List Nat := [176,2240,262,290,1664,772,336,194,2180,3328,672,1296,1792,208,2308,162,134,800,1168,2368,304,3200,
  322,644,4384,140,5376,168,4356,1160,4416,296,5248,328,4228,200,4256,1288,4288,268,88,4130,524,1544,
  4162,6148,42,5632,4144,3080,2060,4176,552,5136,2120,4102,74,4612,56,7168,1048,6208,14,4640,6400,152,
  4354,2184,4368,138,4864,2312,4226,776,4240,648,6272,266,4736,280,4168,4108,4136,5128,6152,4106,4616,
  4120,4232,4360]
def zg21 : List Nat := [1032611138292048,3470782159534368,1032890126353488]
set_option maxRecDepth 100000 in
def zh21 : Strict.head zg21 zP21 zq21 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc21_0 : List Cert := [P [2081,577,385,1027,21,322,1124,2578] (Z [3476279717409888,3459718398555408,890228361775968] []),
  P [385,2081,1027,577,21,138,1124,2578] (Z [3459718398555408,3547335668479248] []), P [385,577,1027,
  21,2081,1124,4176,2578] (Z [3466929892637088,3565885928651088] []), Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt21_0 : Strict.chunk 1 zg21 zP21 zq21 0 zc21_0 = true := by decide +kernel
theorem zs21 : StateOK 1 zP21 zq21 := headS zh21
    (show Cov 1 zg21 zP21 zq21 0 5 from chunkS zt21_0)

def zP22 : List Nat := [2081,577,385,21,1027,2578,4448]
set_option maxRecDepth 100000 in
def zq22 : List Nat := [2116,38,1104,1568,3076,1540,1072,3136,70,548,176,2240,262,1664,772,194,2180,3328,672,1296,1792,208,
  2308,162,134,1168,3200,644,1156,1184,196,1284,164,1216,1060,1092,140,168,1160,5248,4228,200,1288,
  268,44,1096,5124,1064,76,1036,88,524,1544,6148,42,5632,3080,2060,552,5136,2120,4102,74,4612,56,7168,
  1048,14,152,2184,138,2312,4226,776,4240,648,6272,266,4736,280,4108,5128,6152,4106,4616,4120,4232]
def zg22 : List Nat := [3547816754688528,3539020661471808]
set_option maxRecDepth 100000 in
def zh22 : Strict.head zg22 zP22 zq22 36 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_0 : List Cert := [P [1027,385,577,21,2081,548,2578,4448] (Z [] [[2456060225529603,16432,6167,9236,337,33298,75776,
  19462,28674,49221,17159,8771,41257,71169]])]
set_option maxRecDepth 100000 in
def zt22_0 : Strict.chunk 1 zg22 zP22 zq22 0 zc22_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_1 : List Cert := [P [2081,385,1027,21,577,2578,70,4448] (Z [] [[3420070765507338,33298,6163,16432,343,9237,100353,
  3202,2629,49219,17675,41256,1126,71168],[1414706735778108,33296,6162,16437,344,9233,100357,3209,
  18951,49218,17670,41260,1120,71180],[2165098259500128,33304,6160,16433,346,9243,100353,10757,3207,
  49216,17666,41252,1125,71178],[2841641517888108,33301,6164,16439,337,9235,100354,36995,3212,49220,
  17672,41248,1122,71169],[1744427821005333,33296,6163,16434,337,9240,100358,2632,19460,36930,24646,
  41257,1132,71173]])]
set_option maxRecDepth 100000 in
def zt22_1 : Strict.chunk 1 zg22 zP22 zq22 1 zc22_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_2 : List Cert := [P [1027,2081,385,577,21,1540,2578,4448] (Z [3574067610335808] [[2014666458577968,16434,33299,6165,
  9232,340,73859,100354,65638,82176,10753,24647,41253,71178],[2627865576311883,16436,33304,6162,9243,
  336,37001,227,16769,2688,35847,24645,41250,71173],[3420070765507338,16438,33307,6160,9234,339,73862,
  36995,224,16779,2690,24641,41258,71176]])]
set_option maxRecDepth 100000 in
def zt22_2 : Strict.chunk 1 zg22 zP22 zq22 2 zc22_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_3 : List Cert := [P [21,385,1027,577,2081,2578,208,4448] (Z [] [])]
set_option maxRecDepth 100000 in
def zt22_3 : Strict.chunk 1 zg22 zP22 zq22 3 zc22_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_4 : List Cert := [P [385,1027,21,2081,577,672,2578,4448] (Z [3574067610335808] [])]
set_option maxRecDepth 100000 in
def zt22_4 : Strict.chunk 1 zg22 zP22 zq22 4 zc22_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_5 : List Cert := [P [385,577,21,1027,2081,1296,4448,2578] (Z [3547816754688528] [])]
set_option maxRecDepth 100000 in
def zt22_5 : Strict.chunk 1 zg22 zP22 zq22 5 zc22_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_6 : List Cert := [P [385,2081,21,1027,577,4448,3200,2578] (Z [] [])]
set_option maxRecDepth 100000 in
def zt22_6 : Strict.chunk 1 zg22 zP22 zq22 6 zc22_6 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_7 : List Cert := [P [21,1027,385,2081,577,4448,2308,2578] (Z [] [])]
set_option maxRecDepth 100000 in
def zt22_7 : Strict.chunk 1 zg22 zP22 zq22 7 zc22_7 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_8 : List Cert := [P [2081,385,21,1027,577,2578,1168,4448] (Z [3547816754688528] []), P [2081,1027,385,577,21,2578,
  1156,4448] (Z [3547816754688528,3574067610335808] [])]
set_option maxRecDepth 100000 in
def zt22_8 : Strict.chunk 1 zg22 zP22 zq22 8 zc22_8 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_9 : List Cert := [P [385,2081,21,577,1027,1216,2578,4448] (Z [] []), P [577,1027,385,21,2081,4448,1284,2578] (Z
  [3574067610335808,3547816754688528] []), P [1027,577,385,2081,21,2578,1092,4448] (Z
  [3574067610335808] []), P [385,21,2081,1027,577,4448,1160,2578] (Z [3547816754688528] [])]
set_option maxRecDepth 100000 in
def zt22_9 : Strict.chunk 1 zg22 zP22 zq22 10 zc22_9 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc22_10 : List Cert := [P [2081,385,21,1027,577,4448,200,2578] (Z [3574067610335808] []), P [385,2081,1027,577,21,4448,4228,
  2578] (Z [3547816754688528] []), P [21,2081,385,1027,577,4448,2578,268] (Z [3547816754688528] []),
  P [385,21,1027,577,2081,76,2578,4448] (Z [] []), P [21,385,2081,1027,577,2578,4448,5124] (Z
  [3539020661471808,3547816754688528] []), P [385,1027,577,21,2081,1036,4448,2578] (Z
  [3574067610335808,3539020661471808] []), P [577,21,1027,385,2081,2578,56,4448] (Z [] []), P [2081,
  1027,21,577,385,2060,2578,4448] (Z [] []), P [385,21,1027,2081,577,4448,4612,2578] (Z [] []), P [21,
  1027,577,2081,385,2578,4448,2120] (Z [3574067610335808] []), P [21,577,2081,1027,385,4448,4102,
  2578] (Z [3547816754688528] []), P [1027,577,2081,385,21,4448,14,2578] (Z [3547816754688528] []), P
  [21,385,1027,2081,577,4448,2578,138] (Z [3547816754688528] []), P [1027,21,385,2081,577,648,2578,
  4448] (Z [3574067610335808] []), P [1027,21,385,577,2081,776,2578,4448] (Z [3574067610335808] []),
  Z [3547816754688528] [], P [21,385,1027,2081,577,4448,2578,4736] (Z [3574067610335808] []), Z
  [3547816754688528] [], Z [] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt22_10 : Strict.chunk 1 zg22 zP22 zq22 14 zc22_10 = true := by decide +kernel
theorem zs22 : StateOK 1 zP22 zq22 := headS zh22
    ((show Cov 1 zg22 zP22 zq22 0 1 from chunkS zt22_0)
    |>.trans (show Cov 1 zg22 zP22 zq22 1 2 from chunkS zt22_1)
    |>.trans (show Cov 1 zg22 zP22 zq22 2 3 from chunkS zt22_2)
    |>.trans (show Cov 1 zg22 zP22 zq22 3 4 from chunkS zt22_3)
    |>.trans (show Cov 1 zg22 zP22 zq22 4 5 from chunkS zt22_4)
    |>.trans (show Cov 1 zg22 zP22 zq22 5 6 from chunkS zt22_5)
    |>.trans (show Cov 1 zg22 zP22 zq22 6 7 from chunkS zt22_6)
    |>.trans (show Cov 1 zg22 zP22 zq22 7 8 from chunkS zt22_7)
    |>.trans (show Cov 1 zg22 zP22 zq22 8 10 from chunkS zt22_8)
    |>.trans (show Cov 1 zg22 zP22 zq22 10 14 from chunkS zt22_9)
    |>.trans (show Cov 1 zg22 zP22 zq22 14 36 from chunkS zt22_10))

def zP23 : List Nat := [2081,577,385,21,1027,2578,4196]
set_option maxRecDepth 100000 in
def zq23 : List Nat := [1104,1568,3076,1540,1072,3136,176,2240,262,290,1664,772,336,194,2180,3328,672,1296,1792,208,2308,
  162,134,800,1168,2368,304,3200,322,644,1156,1184,1344,1284,1312,1216,140,5376,168,1160,296,5248,328,
  200,1288,268,1096,1064,1036,88,524,1544,42,5632,3080,2060,552,5136,2120,74,56,7168,1048,14,6400,152,
  4354,2184,4368,138,4864,2312,4226,776,4240,648,6272,266,4736,280,5128,6152,4106,4616,4120,4232,4360]
def zg23 : List Nat := [3547816754688528,3547331641947408]
set_option maxRecDepth 100000 in
def zh23 : Strict.head zg23 zP23 zq23 21 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc23_0 : List Cert := [P [577,385,2081,21,1027,2578,4196,1072] (Z [3582859677020688] [])]
set_option maxRecDepth 100000 in
def zt23_0 : Strict.chunk 1 zg23 zP23 zq23 0 zc23_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc23_1 : List Cert := [P [385,1027,577,21,2081,4196,208,2578] (Z [] []), P [21,577,2081,385,1027,194,2578,4196] (Z
  [3459718398555408] [])]
set_option maxRecDepth 100000 in
def zt23_1 : Strict.chunk 1 zg23 zP23 zq23 1 zc23_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc23_2 : List Cert := [P [577,2081,21,385,1027,3328,4196,2578] (Z [3582520039388688] []), P [2081,385,21,577,1027,1344,
  4196,2578] (Z [3459718398555408] []), P [21,577,385,1027,2081,4196,2578,328] (Z [3459718398555408]
  []), P [385,21,2081,577,1027,5248,4196,2578] (Z [3582520039388688,3547816754688528] []), P [577,21,
  385,2081,1027,2578,4196,1288] (Z [3547816754688528,3459855820600848] []), P [385,1027,2081,577,21,
  4196,2578,1064] (Z [3582516012856848,3582859677020688] []), P [577,2081,385,1027,21,56,4196,2578]
  (Z [3582859677020688] []), P [21,385,1027,2081,577,2578,3080,4196] (Z [3582516012856848,
  3582859677020688] []), P [2081,385,1027,21,577,2578,14,4196] (Z [3547816754688528,3582859677020688]
  []), P [385,21,1027,2081,577,7168,2578,4196] (Z [3582520039388688,3582859677020688] []), P [1027,
  2081,21,385,577,4240,4196,2578] (Z [3547816754688528] []), P [1027,577,2081,21,385,776,2578,4196]
  (Z [3459718398555408] []), P [2081,577,21,1027,385,4196,2578,4226] (Z [3459855820600848] []), Z
  [3547335668479248] [], Z [] [], Z [] [], Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt23_2 : Strict.chunk 1 zg23 zP23 zq23 3 zc23_2 = true := by decide +kernel
theorem zs23 : StateOK 1 zP23 zq23 := headS zh23
    ((show Cov 1 zg23 zP23 zq23 0 1 from chunkS zt23_0)
    |>.trans (show Cov 1 zg23 zP23 zq23 1 3 from chunkS zt23_1)
    |>.trans (show Cov 1 zg23 zP23 zq23 3 21 from chunkS zt23_2))

def zP24 : List Nat := [2081,577,385,21,1027,2578,4236]
set_option maxRecDepth 100000 in
def zq24 : List Nat := [112,2116,38,1104,1568,3076,98,1540,1072,3136,70,548,176,2240,262,290,1664,772,336,194,3328,672,
  1296,1792,208,2308,162,800,1168,2368,304,3200,322,292,352,1184,1344,1284,224,1312,1216,324,1060,
  1120,1092,100,4384,5376,4416,296,328,1288,5152,1096,104,1064,5184,4192,88,4130,1544,4162,42,5632,
  4144,3080,4176,552,5136,2120,74,56,7168,1048,6208,4640,6400,4354,4368,4864,2312,776,266,280]
def zg24 : List Nat := [1008357295309488,3547816754688528]
set_option maxRecDepth 100000 in
def zh24 : Strict.head zg24 zP24 zq24 19 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_0 : List Cert := [P [577,385,21,2081,1027,2578,4236,1072] (Z [3401444290212528,868169499853488] [])]
set_option maxRecDepth 100000 in
def zt24_0 : Strict.chunk 1 zg24 zP24 zq24 0 zc24_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_1 : List Cert := [P [2081,385,577,1027,21,1540,2578,4236] (Z [1049588913193488] [])]
set_option maxRecDepth 100000 in
def zt24_1 : Strict.chunk 1 zg24 zP24 zq24 1 zc24_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_2 : List Cert := [P [2081,21,385,1027,577,98,2578,4236] (Z [3547816754688528,1014541964329488] [[2014666458577968,
  33301,336,6161,16435,9234,74241,99336,69892,20555,18693,1577,41259,67785],[2627865576311883,33299,
  345,6164,16442,9232,33927,8837,4482,20544,18693,1574,41256,67784]])]
set_option maxRecDepth 100000 in
def zt24_2 : Strict.chunk 1 zg24 zP24 zq24 2 zc24_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_3 : List Cert := [P [385,1027,577,2081,21,2578,1168,4236] (Z [3547816754688528,1049588913193488] [])]
set_option maxRecDepth 100000 in
def zt24_3 : Strict.chunk 1 zg24 zP24 zq24 3 zc24_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_4 : List Cert := [P [385,577,2081,1027,21,2578,1664,4236] (Z [1049588913193488] [])]
set_option maxRecDepth 100000 in
def zt24_4 : Strict.chunk 1 zg24 zP24 zq24 4 zc24_4 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_5 : List Cert := [P [577,385,21,1027,2081,2578,772,4236] (Z [1049588913193488,3401444290212528] [[2841641517888108,
  9235,6162,336,16438,33301,8834,90117,70152,20608,18951,41249,12356,67777],[1154158050838128,9242,
  6160,345,16433,33298,24708,74240,86023,4742,18949,41256,12363,67777]]), P [385,1027,21,577,2081,
  2578,2368,4236] (Z [1049588913193488] []), P [577,385,21,1027,2081,2578,1296,4236] (Z
  [1049588913193488,3547816754688528] [])]
set_option maxRecDepth 100000 in
def zt24_5 : Strict.chunk 1 zg24 zP24 zq24 5 zc24_5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc24_6 : List Cert := [P [1027,385,21,577,2081,1284,2578,4236] (Z [1014541964329488,1049588913193488] []), P [577,385,21,
  1027,2081,2578,4236,1312] (Z [868169499853488,1049588913193488] []), P [577,21,1027,385,2081,2578,
  224,4236] (Z [1049588913193488,3547816754688528] []), P [385,21,577,1027,2081,100,4236,2578] (Z
  [1049588913193488,1014541964329488] []), Z [3401444290212528,1008357295309488] [], P [577,385,2081,
  1027,21,5376,4236,2578] (Z [3547816754688528] []), P [1027,2081,385,577,21,2578,104,4236] (Z
  [3547816754688528] []), P [577,385,2081,1027,21,5136,2578,4236] (Z [3547816754688528] []), P [2081,
  1027,385,577,21,4236,2120,2578] (Z [] []), Z [3547816754688528] [], Z [] []]
set_option maxRecDepth 100000 in
def zt24_6 : Strict.chunk 1 zg24 zP24 zq24 8 zc24_6 = true := by decide +kernel
theorem zs24 : StateOK 1 zP24 zq24 := headS zh24
    ((show Cov 1 zg24 zP24 zq24 0 1 from chunkS zt24_0)
    |>.trans (show Cov 1 zg24 zP24 zq24 1 2 from chunkS zt24_1)
    |>.trans (show Cov 1 zg24 zP24 zq24 2 3 from chunkS zt24_2)
    |>.trans (show Cov 1 zg24 zP24 zq24 3 4 from chunkS zt24_3)
    |>.trans (show Cov 1 zg24 zP24 zq24 4 5 from chunkS zt24_4)
    |>.trans (show Cov 1 zg24 zP24 zq24 5 8 from chunkS zt24_5)
    |>.trans (show Cov 1 zg24 zP24 zq24 8 19 from chunkS zt24_6))

def zP25 : List Nat := [2081,577,385,21,1027,2578,5160]
set_option maxRecDepth 100000 in
def zq25 : List Nat := [112,2116,38,1104,3076,98,1540,3136,70,548,176,2240,262,290,1664,772,336,194,2180,3328,672,1296,
  1792,208,2308,162,134,800,1168,2368,304,3200,322,644,292,352,1156,1344,196,1284,224,164,1216,324,
  1092,100,140,4356,4416,328,4228,200,4288,268,4164,76,88,524,4162,6148,2060,4176,2120,4102,74,4612,
  6208,14,6400,152,4354,2184,4368,138,4864,2312,4226,776,4240,648,6272,266,4736,280]
def zg25 : List Nat := [867821809157808,868169499853488,1049245249029648]
set_option maxRecDepth 100000 in
def zh25 : Strict.head zg25 zP25 zq25 16 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc25_0 : List Cert := [P [2081,385,577,1027,21,2578,5160,1540] (Z [1049588913193488,1049584886661648] []), P [385,21,1027,
  577,2081,2578,70,5160] (Z [1049241222497808,1049245249029648,1049588913193488] [])]
set_option maxRecDepth 100000 in
def zt25_0 : Strict.chunk 1 zg25 zP25 zq25 0 zc25_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc25_1 : List Cert := [P [385,2081,21,1027,577,5160,3136,2578] (Z [1049588913193488,3582859677020688] [])]
set_option maxRecDepth 100000 in
def zt25_1 : Strict.chunk 1 zg25 zP25 zq25 2 zc25_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc25_2 : List Cert := [P [385,21,1027,577,2081,5160,1792,2578] (Z [1049588913193488] []), P [577,1027,385,2081,21,5160,
  2578,262] (Z [1049588913193488] [])]
set_option maxRecDepth 100000 in
def zt25_2 : Strict.chunk 1 zg25 zP25 zq25 3 zc25_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc25_3 : List Cert := [P [385,577,1027,2081,21,3200,2578,5160] (Z [1049588913193488,3582520039388688] []), P [1027,385,577,
  2081,21,5160,208,2578] (Z [1049588913193488,868169499853488] []), P [2081,1027,385,21,577,1216,2578,
  5160] (Z [1049588913193488] []), P [385,2081,577,1027,21,324,2578,5160] (Z [1049245249029648,
  3401100626048688,3582520039388688] []), P [2081,385,21,577,1027,2578,100,5160] (Z [3582516012856848,
  3582520039388688,1049241222497808] []), P [1027,385,21,577,2081,2578,4416,5160] (Z
  [3401444290212528] []), P [385,1027,577,2081,21,76,5160,2578] (Z [3401100626048688,
  3401440263680688] []), P [385,1027,577,2081,21,2578,4612,5160] (Z [3401444290212528,
  3401440263680688] []), P [577,385,2081,21,1027,2578,5160,2060] (Z [3582859677020688] []), P [577,
  385,21,1027,2081,5160,138,2578] (Z [3582520039388688] []), P [2081,385,1027,21,577,4864,2578,5160]
  (Z [] [])]
set_option maxRecDepth 100000 in
def zt25_3 : Strict.chunk 1 zg25 zP25 zq25 5 zc25_3 = true := by decide +kernel
theorem zs25 : StateOK 1 zP25 zq25 := headS zh25
    ((show Cov 1 zg25 zP25 zq25 0 2 from chunkS zt25_0)
    |>.trans (show Cov 1 zg25 zP25 zq25 2 3 from chunkS zt25_1)
    |>.trans (show Cov 1 zg25 zP25 zq25 3 5 from chunkS zt25_2)
    |>.trans (show Cov 1 zg25 zP25 zq25 5 16 from chunkS zt25_3))

def zP26 : List Nat := [2081,577,385,21,1027,300,7296]
set_option maxRecDepth 100000 in
def zq26 : List Nat := [2816,224,50,274,196,2564,560,336,134,2054,2368,672,1072,1296,644,2116,2306,162,112,784,2114,642,
  1104,1552,2562,194,530,82,1568,1344,98,770,1092,1540,1792,1120,546,322,70,518,2128,656,2066,146,208,
  2576,2320,176,4162,4610,152,2072,4114,4176,4624,4864,4192,4130,4354,4164,4612,4102,4416,4640,26,200,
  2568,1048,648,2120,2058,138,88,536,4144,4368,1544,1096,522,74,4106,4168,4616,4120]
def zg26 : List Nat := [935235683469888,3512277043261968,3582657595453968]
set_option maxRecDepth 100000 in
def zh26 : Strict.head zg26 zP26 zq26 20 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc26_0 : List Cert := [P [577,2081,21,385,1027,672,300,7296] (Z [988028611971648] [])]
set_option maxRecDepth 100000 in
def zt26_0 : Strict.chunk 1 zg26 zP26 zq26 0 zc26_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc26_1 : List Cert := [P [21,2081,577,385,1027,7296,2066,300] (Z [3582657595453968] [])]
set_option maxRecDepth 100000 in
def zt26_1 : Strict.chunk 1 zg26 zP26 zq26 1 zc26_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc26_2 : List Cert := [P [577,21,385,1027,2081,7296,300,1344] (Z [] [])]
set_option maxRecDepth 100000 in
def zt26_2 : Strict.chunk 1 zg26 zP26 zq26 2 zc26_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc26_3 : List Cert := [P [385,577,2081,1027,21,2562,300,7296] (Z [] []), P [2081,577,21,385,1027,300,7296,1296] (Z
  [3582657595453968] []), P [1027,577,385,2081,21,300,7296,176] (Z [3582657595453968] []), P [2081,
  577,21,1027,385,70,7296,300] (Z [3512483151360528] []), P [577,385,1027,2081,21,7296,82,300] (Z
  [988028611971648,935235683469888] [])]
set_option maxRecDepth 100000 in
def zt26_3 : Strict.chunk 1 zg26 zP26 zq26 3 zc26_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc26_4 : List Cert := [P [577,385,2081,1027,21,2128,300,7296] (Z [] []), P [385,577,1027,21,2081,1540,7296,300] (Z
  [3512483151360528,935235683469888] []), P [385,577,1027,21,2081,88,300,7296] (Z [3512483151360528]
  []), P [577,21,2081,1027,385,7296,4354,300] (Z [3582657595453968] []), P [385,577,1027,21,2081,300,
  26,7296] (Z [3582657595453968,3512483151360528] []), P [577,21,385,2081,1027,74,7296,300] (Z
  [3512483151360528] []), P [577,1027,21,2081,385,300,648,7296] (Z [] []), Z [3512483151360528] [], P
  [385,2081,577,1027,21,300,7296,1048] (Z [3512277043261968] []), P [1027,21,2081,385,577,300,4144,
  7296] (Z [3582657595453968] []), Z [] [], Z [] []]
set_option maxRecDepth 100000 in
def zt26_4 : Strict.chunk 1 zg26 zP26 zq26 8 zc26_4 = true := by decide +kernel
theorem zs26 : StateOK 1 zP26 zq26 := headS zh26
    ((show Cov 1 zg26 zP26 zq26 0 1 from chunkS zt26_0)
    |>.trans (show Cov 1 zg26 zP26 zq26 1 2 from chunkS zt26_1)
    |>.trans (show Cov 1 zg26 zP26 zq26 2 3 from chunkS zt26_2)
    |>.trans (show Cov 1 zg26 zP26 zq26 3 8 from chunkS zt26_3)
    |>.trans (show Cov 1 zg26 zP26 zq26 8 20 from chunkS zt26_4))

def zP27 : List Nat := [2081,577,385,21,1027,300,7680]
set_option maxRecDepth 100000 in
def zq27 : List Nat := [1156,224,50,274,196,1184,560,336,134,2054,2368,672,1072,1296,644,2116,2306,162,112,784,2114,642,
  1104,194,1216,530,82,1344,98,770,1092,1120,546,322,70,518,2178,2128,656,1168,2240,2066,146,208,2192,
  2180,2320,176,4162,2184,152,2072,4114,4226,4176,4288,4192,4130,4354,4164,4102,4416,26,200,1048,648,
  2120,2058,138,88,536,1160,4228,4256,4144,4368,4240,1096,522,74,4106,4168,4232,4120]
def zg27 : List Nat := [3581832827515488,935177986951488]
set_option maxRecDepth 100000 in
def zh27 : Strict.head zg27 zP27 zq27 17 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc27_0 : List Cert := [P [21,2081,577,385,1027,300,7680,644] (Z [] [[2014666458577968,346,33300,9238,6161,16435,33833,
  66092,17922,2822,12546,4809,122890,10304],[3420070765507338,336,33299,9234,6165,16438,8359,33825,
  66080,2817,12550,4812,122892,10312]])]
set_option maxRecDepth 100000 in
def zt27_0 : Strict.chunk 1 zg27 zP27 zq27 0 zc27_0 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc27_1 : List Cert := [P [1027,21,2081,577,385,300,7680,162] (Z [] [])]
set_option maxRecDepth 100000 in
def zt27_1 : Strict.chunk 1 zg27 zP27 zq27 1 zc27_1 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc27_2 : List Cert := [P [21,2081,577,385,1027,336,7680,300] (Z [] [[1252917660691638,337,33296,9235,6162,16438,66596,
  17921,8738,2822,3145,5381,122891,4804],[198086689789233,342,33296,9235,6165,16436,33825,67078,8741,
  2818,3140,5376,122882,4801],[692433127244208,340,33296,9238,6163,16437,33827,66084,17930,2817,3143,
  5376,122881,4809]])]
set_option maxRecDepth 100000 in
def zt27_2 : Strict.chunk 1 zg27 zP27 zq27 2 zc27_2 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc27_3 : List Cert := [P [21,1027,577,385,2081,672,300,7680] (Z [] []), P [21,577,385,1027,2081,176,7680,300] (Z
  [3582837128640528,3581832827515488] [[2841641517888108,336,9235,6164,16433,33303,17541,8352,33163,
  34885,33826,2818,122884,4803],[1154158050838128,348,9239,6160,16435,33306,17536,8358,34946,37124,
  33832,2821,122885,4803],[1744427821005333,338,9232,6168,16436,33301,69892,67649,66087,17922,33827,
  2825,122888,4803],[198086689789233,342,9237,6169,16439,33296,69895,67653,67078,8737,33828,2818,
  122882,4804],[2853685067253633,342,9240,6165,16435,33305,17540,8361,67714,33152,34881,2826,122887,
  4803],[692433127244208,341,9233,6166,16432,33299,17541,8358,66596,67719,34881,2816,122892,4804],
  [2417556034401603,338,9235,6164,16442,33304,69896,67655,66596,8743,17926,2825,122882,4803]]), P
  [1027,21,2081,385,577,7680,208,300] (Z [3582837128640528] [])]
set_option maxRecDepth 100000 in
def zt27_3 : Strict.chunk 1 zg27 zP27 zq27 3 zc27_3 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc27_4 : List Cert := [P [577,21,2081,385,1027,7680,2192,300] (Z [3581806252603488,3581832827515488] []), P [385,577,1027,
  2081,21,2320,300,7680] (Z [3581832827515488] []), P [1027,21,2081,385,577,300,7680,656] (Z
  [3582837128640528] []), P [577,1027,385,21,2081,300,152,7680] (Z [3582837128640528,
  3581806252603488] []), P [21,385,2081,1027,577,7680,300,4192] (Z [3582837128640528] []), P [385,
  1027,2081,21,577,300,4176,7680] (Z [] []), P [577,385,21,1027,2081,4416,300,7680] (Z [] []), P
  [2081,385,1027,577,21,300,7680,4144] (Z [3581832827515488] []), Z [3582837128640528] [], Z
  [3582837128640528] [], Z [] []]
set_option maxRecDepth 100000 in
def zt27_4 : Strict.chunk 1 zg27 zP27 zq27 6 zc27_4 = true := by decide +kernel
theorem zs27 : StateOK 1 zP27 zq27 := headS zh27
    ((show Cov 1 zg27 zP27 zq27 0 1 from chunkS zt27_0)
    |>.trans (show Cov 1 zg27 zP27 zq27 1 2 from chunkS zt27_1)
    |>.trans (show Cov 1 zg27 zP27 zq27 2 3 from chunkS zt27_2)
    |>.trans (show Cov 1 zg27 zP27 zq27 3 6 from chunkS zt27_3)
    |>.trans (show Cov 1 zg27 zP27 zq27 6 17 from chunkS zt27_4))

def zP28 : List Nat := [2081,577,385,21,1027,300,6288]
set_option maxRecDepth 100000 in
def zq28 : List Nat := [1156,3076,2816,224,50,274,196,2564,3328,1184,560,336,134,2054,2368,672,1072,1296,644,2116,2306,162,
  112,784,2114,642,1104,1552,1664,3136,2562,194,3584,1216,530,82,1568,1344,98,770,1092,1540,1792,1120,
  546,322,70,518,5632,5184,4162,4610,5124,4864,4192,4130,4354,4164,4612,5376,5152,4102,4416,4640,26,
  200,2568,1048,648,2120,2058,138,88,536,1160,3080,1544,1096,522,74,4106,4168,4616,5128]
def zg28 : List Nat := [939687870515088,3458069198222688]
set_option maxRecDepth 100000 in
def zh28 : Strict.head zg28 zP28 zq28 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
def zc28_0 : List Cert := [P [1027,2081,577,21,385,6288,300,196] (Z [3572968098902688,934121676785568] []), P [1027,385,21,
  2081,577,546,300,6288] (Z [3577889393424528,3577915968336528] []), Z [3454758851917968] [], P [21,
  385,2081,1027,577,6288,300,200] (Z [3572968098902688,3449822793905568] []), Z [] []]
set_option maxRecDepth 100000 in
def zt28_0 : Strict.chunk 1 zg28 zP28 zq28 0 zc28_0 = true := by decide +kernel
theorem zs28 : StateOK 1 zP28 zq28 := headS zh28
    (show Cov 1 zg28 zP28 zq28 0 5 from chunkS zt28_0)

def Ks : List (List Nat × List Nat) :=
  [(zP0, zq0), (zP1, zq1), (zP2, zq2), (zP3, zq3), (zP4, zq4), (zP5, zq5), (zP6, zq6), (zP7, zq7), (zP8, zq8), (zP9, zq9), (zP10, zq10), (zP11, zq11), (zP12, zq12), (zP13, zq13), (zP14, zq14), (zP15, zq15), (zP16, zq16), (zP17, zq17), (zP18, zq18), (zP19, zq19), (zP20, zq20), (zP21, zq21), (zP22, zq22), (zP23, zq23), (zP24, zq24), (zP25, zq25), (zP26, zq26), (zP27, zq27), (zP28, zq28)]

set_option maxRecDepth 100000 in
def top : Cert := S [15,23,27,29,39,43,45,51,53,57,71,75,77,83,85,89,99,101,105,113,135,139,141,147,149,153,163,165,
  169,177,195,197,201,209,225,263,267,269,275,277,281,291,293,297,305,323,325,329,337,353,387,389,393,
  401,417,449,519,523,525,531,533,537,547,549,553,561,579,581,585,593,609,643,645,649,657,673,705,771,
  773,777,785,801,833,897,1031,1035,1037,1043,1045,1049,1059,1061,1065,1073,1091,1093,1097,1105,1121,
  1155,1157,1161,1169,1185,1217,1283,1285,1289,1297,1313,1345,1409,1539,1541,1545,1553,1569,1601,1665,
  1793,2055,2059,2061,2067,2069,2073,2083,2085,2089,2097,2115,2117,2121,2129,2145,2179,2181,2185,2193,
  2209,2241,2307,2309,2313,2321,2337,2369,2433,2563,2565,2569,2577,2593,2625,2689,2817,3075,3077,3081,
  3089,3105,3137,3201,3329,3585,4103,4107,4109,4115,4117,4121,4131,4133,4137,4145,4163,4165,4169,4177,
  4193,4227,4229,4233,4241,4257,4289,4355,4357,4361,4369,4385,4417,4481,4611,4613,4617,4625,4641,4673,
  4737,4865,5123,5125,5129,5137,5153,5185,5249,5377,5633,6147,6149,6153,6161,6177,6209,6273,6401,6657,
  7169,7,11,13,19,21,25,35,37,41,49,67,69,73,81,97,131,133,137,145,161,193,259,261,265,273,289,321,
  385,515,517,521,529,545,577,641,769,1027,1029,1033,1041,1057,1089,1153,1281,1537,2051,2053,2057,
  2065,2081,2113,2177,2305,2561,3073,4099,4101,4105,4113,4129,4161,4225,4353,4609,5121,6145,30,46,54,
  58,60,78,86,90,92,102,106,108,114,116,120,142,150,154,156,166,170,172,178,180,184,198,202,204,210,
  212,216,226,228,232,240,270,278,282,284,294,298,300,306,308,312,326,330,332,338,340,344,354,356,360,
  368,390,394,396,402,404,408,418,420,424,432,450,452,456,464,480,526,534,538,540,550,554,556,562,564,
  568,582,586,588,594,596,600,610,612,616,624,646,650,652,658,660,664,674,676,680,688,706,708,712,720,
  736,774,778,780,786,788,792,802,804,808,816,834,836,840,848,864,898,900,904,912,928,960,1038,1046,
  1050,1052,1062,1066,1068,1074,1076,1080,1094,1098,1100,1106,1108,1112,1122,1124,1128,1136,1158,1162,
  1164,1170,1172,1176,1186,1188,1192,1200,1218,1220,1224,1232,1248,1286,1290,1292,1298,1300,1304,1314,
  1316,1320,1328,1346,1348,1352,1360,1376,1410,1412,1416,1424,1440,1472,1542,1546,1548,1554,1556,1560,
  1570,1572,1576,1584,1602,1604,1608,1616,1632,1666,1668,1672,1680,1696,1728,1794,1796,1800,1808,1824,
  1856,1920,2062,2070,2074,2076,2086,2090,2092,2098,2100,2104,2118,2122,2124,2130,2132,2136,2146,2148,
  2152,2160,2182,2186,2188,2194,2196,2200,2210,2212,2216,2224,2242,2244,2248,2256,2272,2310,2314,2316,
  2322,2324,2328,2338,2340,2344,2352,2370,2372,2376,2384,2400,2434,2436,2440,2448,2464,2496,2566,2570,
  2572,2578,2580,2584,2594,2596,2600,2608,2626,2628,2632,2640,2656,2690,2692,2696,2704,2720,2752,2818,
  2820,2824,2832,2848,2880,2944,3078,3082,3084,3090,3092,3096,3106,3108,3112,3120,3138,3140,3144,3152,
  3168,3202,3204,3208,3216,3232,3264,3330,3332,3336,3344,3360,3392,3456,3586,3588,3592,3600,3616,3648,
  3712,3840,4110,4118,4122,4124,4134,4138,4140,4146,4148,4152,4166,4170,4172,4178,4180,4184,4194,4196,
  4200,4208,4230,4234,4236,4242,4244,4248,4258,4260,4264,4272,4290,4292,4296,4304,4320,4358,4362,4364,
  4370,4372,4376,4386,4388,4392,4400,4418,4420,4424,4432,4448,4482,4484,4488,4496,4512,4544,4614,4618,
  4620,4626,4628,4632,4642,4644,4648,4656,4674,4676,4680,4688,4704,4738,4740,4744,4752,4768,4800,4866,
  4868,4872,4880,4896,4928,4992,5126,5130,5132,5138,5140,5144,5154,5156,5160,5168,5186,5188,5192,5200,
  5216,5250,5252,5256,5264,5280,5312,5378,5380,5384,5392,5408,5440,5504,5634,5636,5640,5648,5664,5696,
  5760,5888,6150,6154,6156,6162,6164,6168,6178,6180,6184,6192,6210,6212,6216,6224,6240,6274,6276,6280,
  6288,6304,6336,6402,6404,6408,6416,6432,6464,6528,6658,6660,6664,6672,6688,6720,6784,6912,7170,7172,
  7176,7184,7200,7232,7296,7424,7680,14,22,26,28,38,42,44,50,52,56,70,74,76,82,84,88,98,100,104,112,
  134,138,140,146,148,152,162,164,168,176,194,196,200,208,224,262,266,268,274,276,280,290,292,296,304,
  322,324,328,336,352,386,388,392,400,416,448,518,522,524,530,532,536,546,548,552,560,578,580,584,592,
  608,642,644,648,656,672,704,770,772,776,784,800,832,896,1030,1034,1036,1042,1044,1048,1058,1060,
  1064,1072,1090,1092,1096,1104,1120,1154,1156,1160,1168,1184,1216,1282,1284,1288,1296,1312,1344,1408,
  1538,1540,1544,1552,1568,1600,1664,1792,2054,2058,2060,2066,2068,2072,2082,2084,2088,2096,2114,2116,
  2120,2128,2144,2178,2180,2184,2192,2208,2240,2306,2308,2312,2320,2336,2368,2432,2562,2564,2568,2576,
  2592,2624,2688,2816,3074,3076,3080,3088,3104,3136,3200,3328,3584,4102,4106,4108,4114,4116,4120,4130,
  4132,4136,4144,4162,4164,4168,4176,4192,4226,4228,4232,4240,4256,4288,4354,4356,4360,4368,4384,4416,
  4480,4610,4612,4616,4624,4640,4672,4736,4864,5122,5124,5128,5136,5152,5184,5248,5376,5632,6146,6148,
  6152,6160,6176,6208,6272,6400,6656,7168] (G [2755872320274768,2899105464656208] (C (G
  [2441093842037568,2950851158353488] (C V (C (G [3311218580366928,3241096025318928] (C (G
  [2369020129260048,2752860229282368] (C (G [993596766497088,2121122133166608] (C (S [4482,3108,4512,
  912,1824,2690,5408,1808,2566,270,6168,2200,3586,1410,2216,4392,6304,6184,5392,2092,4376,4496,3202,
  778,6164,6150,3092,774,2076,1286,2600,4388,2584,4358,2570,4372,2186,4362,6288,408,928,7184,898,7170,
  424,7200,394,6274,1424,6180,1440,3616,804,3600,788,2062,5378,6154,300,2704,284,2720,1316,2580,1300,
  2596,1794,3078,792,3232,808,3216,5156,526,4264,5126,1666,1556,1572,650,4110,4248,5250,1680,1542,540,
  1696,5140,556,4234,5264,4140,664,5280,4124,680,2572,7296,904,7172,1920,1796,3588,780,3712,5504,6156,
  4488,6280,5380,2696,4364,616,586,1218,1248,232,736,4304,216,5186,720,1094,4320,4166,596,612,108,
  1602,1232,4290,4200,78,4184,92,4170,600,1108,1124,706,202,5200,5216,1632,1616,582,4180,4196,3168,
  834,464,1346,2242,480,2152,2136,4418,4432,2256,4448,2118,360,6240,344,6210,330,6224,2626,340,2122,
  450,3152,356,2272,1376,2656,1360,2640,326,3138,2148,848,2132,864,2632,4544,6212,840,960,3140,836,
  2124,4424,6336,1472,3648,1348,2248,2752,5440,6216,456,7232,332,2628,1856,3264,4420,4172,588,1604,
  5188,712,4296,1728,5312,770,2208,800,2178,1282,2592,2562,276,262,4368,2088,296,2192,280,6146,2054,
  3074,784,3104,386,3088,266,416,6160,400,6176,4384,2072,4354,2058,292,2576,1296,2084,1312,2068,152,
  5136,1538,672,1154,4240,4136,4256,1030,552,4120,4102,522,4116,518,168,44,656,5152,28,4106,138,4226,
  1168,4132,536,1184,1568,1044,548,1552,1060,532,14,642,5122,4480,896,2568,4356,2184,4360,6148,7168,
  392,6272,1408,3584,772,2060,5376,6152,268,2688,1284,2564,1792,3076,776,3200,5124,1664,1540,524,4232,
  5248,4108,648,1090,224,4176,70,4192,578,84,74,100,104,88,4162,208,194,1104,1120,608,592,2114,352,
  2128,322,2144,336,584,1216,4288,76,4168,1092,704,200,5184,1600,580,4164,328,6208,448,2120,4416,2240,
  1344,2624,324,3136,2116,832] (G [3425630050943808,733909618099008] (C V (C (G [2192605334222928,
  3033800449009728] (C H (C H (C H (C H (C H (C H (C H (C H (E)))))))))) (C V (C (G [2184908756854848,
  3311219902882368] (C H (C H (C H (C H (C H (C H (C H (C H (C H (C H (C H (C H (E)))))))))))))) (C V
  (C V (C V (C V (E))))))))))) (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V
  (E))))))))))))))))) (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (E)))))))))))))))
  (C V (C V (C V (C V (C V (C V (C V (C V (E))))))))))) (C V (C V (C V (C V (E)))))))) (C (G
  [2916357028123248,2069384931329568] (C (G [959563433069088,2071936141183008] (C (G
  [1260424381146048,2951885480862768] (C (G [996800545821888,951388718482848] (C (S [2242,2182,1232,
  1668,1220,1136,1696,802,1316,3600,562,2194,2566,326,166,102,3140,2130,674,1188,3712,178,3392,1680,
  1572,2322,1808,3588,114,198,3264,1200,646,1248,774,1376,2310,1360,2818,1328,338,3840,306,1796,354,
  3332,3216,658,2690,226,3204,210,2370,3344,786,1824,294,1348,3152,2578,1584,550,1124,2118,2820,368,
  2372,356,2384,816,804,2832,240,2692,688,676,228,2244,2256,2704,5380,5440,5200,5264,5760,1560,4230,
  1800,4166,1304,1192,5408,5216,5168,5280,5664,1176,4738,1548,4358,1352,2122,6402,2186,2570,154,3096,
  1576,4134,5188,5312,1100,6210,202,7296,650,1128,6150,1112,6658,1080,4614,538,3144,6162,142,4642,
  7184,1068,2314,5392,778,4626,526,3592,4146,270,4866,1320,330,7424,282,5888,298,46,1224,6274,170,
  5252,4386,1292,4418,3336,4370,2062,4194,3084,4178,78,7232,2074,5648,554,5156,3208,4242,1672,4258,
  1164,4290,106,7172,90,7680,58,5636,2328,6464,2584,2824,4432,4752,4868,4272,568,4644,2696,2316,2572,
  4208,312,360,6404,344,2376,4420,2188,4304,2200,120,6660,300,6416,792,4896,4388,332,2124,6224,6672,
  4320,4196,652,4656,556,4880,808,6912,680,4260,204,6336,108,6212,2136,4292,2248,6288,664,4768,172,
  4400,780,4448,216,6784,184,4740,232,6276,6216,6280,6156,4172,4140,4200,4184,6664,4152,4620,6168,
  4632,4648,4376,4872,4392,4364,4424,6408,4248,4744,4264,4236,4296,4234,4110,5384,5192,4362,6154,5144,
  4618,5160,5256,5132,4170,7176,4122,5640,4138,1344,1168,1792,1296,2306,2562,274,530,518,2178,290,194,
  134,1568,38,146,1664,162,642,1104,1092,2114,3088,1156,1072,1284,322,3328,3200,1184,1312,262,1216,
  1120,2054,770,98,3076,82,3584,50,1540,1552,546,1060,70,3136,2066,292,352,196,656,176,644,772,2192,
  164,2688,672,800,2816,304,2308,336,2240,224,2180,208,100,2116,2128,2576,560,548,784,2564,112,324,
  2368,2320,4356,4176,4736,4228,4164,2120,2184,200,168,44,6272,152,4132,76,6208,2072,4624,552,4864,
  296,328,6400,280,6148,88,6656,56,4612,104,4416,2312,4368,776,4384,268,6160,536,4640,2568,4144,524,
  4192,2060,4240,648,4256,140,4288,1064,5124,5184,2058,5136,4354,1288,74,7168,26,5632,42,4226,1160,
  1048,4610,522,5152,14,4102,1096,6146,138,5248,1036,4162,3080,4114,1544,4130,266,5376,4232,4108,4168,
  4136,4360,4616,6152,4120,4106,5128] (G [867936816842928,864794209274688] (C (G [1014060878120208,
  920392334689968] (C H (C V (C V (C H (C H (C V (C V (C H (C H (C H (C V (C V (C V (C V (C V (C V (C
  V (C V (C V (C V (C V (C V (C V (E))))))))))))))))))))))))) (C (G [3581806252603488,
  3512277043261968] (C V (C V (C H (C V (C V (C H (C V (C H (C V (C V (C V (C V (C V (C V (C V (C V
  (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (C V (E)))))))))))))))))))))))))))))) (C V
  (C V (C V (C V (E))))))))) (C V (C V (C V (C V (C V (C V (C V (C V (C V (E)))))))))))) (C V (C V (C
  V (C V (C V (C V (C V (C V (E))))))))))) (C V (C V (C V (C V (C V (C V (E))))))))) (C V (C V (C V
  (C V (E))))))) (C V (C V (E))))))

set_option maxRecDepth 100000 in
def topOK : Strict.run 1 Ks top [] allB none = true := by decide +kernel

theorem all : StateOK 1 [] allB := by
  refine (run_spec Ks ?_ top [] allB).1 (by rw [← Strict.run_eq]; exact topOK)
  simp only [Ks, List.forall_mem_cons]
  exact ⟨zs0,
    zs1,
    zs2,
    zs3,
    zs4,
    zs5,
    zs6,
    zs7,
    zs8,
    zs9,
    zs10,
    zs11,
    zs12,
    zs13,
    zs14,
    zs15,
    zs16,
    zs17,
    zs18,
    zs19,
    zs20,
    zs21,
    zs22,
    zs23,
    zs24,
    zs25,
    zs26,
    zs27,
    zs28,
    by simp⟩

end StarSearch

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R2.H1 := by
  intro F h1 h2 h3 h4 h5 h6 h7 h8
  refine StarSearch.done StarSearch.all F ⟨h1, h2, h3, h4, h5, h6, h7, fun a ha b hb hne g1 g2 => ?_⟩
  have := h8 a ha b hb hne g1 g2
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first
    | exact absurd h (by decide)
    | exact this
    | rw [Finset.not_nonempty_iff_eq_empty, ← Finset.disjoint_iff_inter_eq_empty]; exact this

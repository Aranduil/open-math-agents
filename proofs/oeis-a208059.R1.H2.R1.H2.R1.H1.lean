import OMAReductions.R_oeis_a208059_R1_H2_R1_H2_R1

/-!
# A208059, starts from 11 through 20

Credit: @yi908478-oss with AI assistance. Digit trail and numerical
reference values: Hans Havermann, https://oeis.org/A208059.

Group the current FIFO queue into a binary tree. Reading a whole block
leaves the old suffix in front of the newly emitted signed digits.
The next value after the block only uses two natural sums. A path in
the final tree specifies which digit completes a visit to zero.
The paths are hints. The kernel checks the transitions and the hit,
without constructing the long, unused tail.
-/

open OMA.S_oeis_a208059

namespace DigitWaves
noncomputable section

inductive Block where
  | one (p n : Nat)
  | app (left right : Block)
open Block

def pos : Block → Nat := Block.rec (fun p _ => p) (fun _ _ x y => x + y)
def neg : Block → Nat := Block.rec (fun _ n => n) (fun _ _ x y => x + y)

def observe : Block → Nat → Nat → Nat → Bool :=
  Block.rec (fun p n a b _ => a + n == b + p)
    (fun l _ u v a b k => if k % 2 = 0 then u a b (k/2)
                         else v (a + neg l) (b + pos l) (k/2))

-- The fallback covers arbitrarily large terms. The outer unrolling
-- keeps kernel evaluation on the concrete instances inexpensive.
def fromNat (f : Nat → Block) (m : Nat) : Block :=
  if h : m < 10 then f m else app (fromNat f (m / 10)) (f (m % 10))
termination_by m
decreasing_by omega

def splitAt (fuel : Nat) (f : Nat → Block) : Nat → Block :=
  Nat.rec (motive := fun _ => Nat → Block) (fromNat f)
    (fun _ g m => if m < 10 then f m else app (g (m/10)) (f (m%10))) fuel

def decimal (p n : Nat) :=
  if n ≤ p then splitAt 7 (fun d => one d 0) (p-n)
  else splitAt 7 (fun d => one 0 d) (n-p)

def emit : Block → Nat → Nat → Block :=
  Block.rec (fun p n a b => decimal (a+n) (b+p))
    (fun l _ u v a b => app (u a b) (v (a + neg l) (b + pos l)))


-- Sum the newly emitted digits without expanding the last two queues.
def digitSum (fuel : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun m => (Nat.digits 10 m).sum)
    (fun _ g m => if m < 10 then m else g (m/10) + m%10) fuel

def pNext : Block → Nat → Nat → Nat :=
  Block.rec (fun p n a b => digitSum 7 (a+n-(b+p)))
    (fun l _ u v a b => u a b + v (a + neg l) (b + pos l))
def nNext : Block → Nat → Nat → Nat :=
  Block.rec (fun p n a b => digitSum 7 (b+p-(a+n)))
    (fun l _ u v a b => u a b + v (a + neg l) (b + pos l))

def inspectNext : Block → Nat → Nat → Nat → Nat → Nat → Bool :=
  Block.rec (fun p n a b => observe (decimal (a+n) (b+p)))
    (fun l _ u v a b c d k => if k % 2 = 0 then u a b c d (k/2)
                  else v (a + neg l) (b + pos l) (c + nNext l a b) (d + pNext l a b) (k/2))

def test : Nat → Nat → Nat → Block → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Block → Nat → Bool)
    (fun a b q k =>
      let c := a + neg q
      let d := b + pos q
      inspectNext (emit q a b) c d (c + nNext q a b) (d + pNext q a b) k)
    (fun _ r a b q k => r (a + neg q) (b + pos q) (emit q a b) k)

def witness (n r path : Nat) : Bool :=
  test r n 0 (decimal n 0) path


def readout : Block → List Int :=
  Block.rec (fun p n => [(p : Int) - n]) (fun _ _ x y => x ++ y)

theorem split_eq (r : Nat) (f : Nat → Block) (m : Nat) :
    splitAt r f m = fromNat f m := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    change (if m < 10 then f m else app (splitAt r f (m/10)) (f (m%10))) = _
    rw [ih, fromNat.eq_1 f m]
    split <;> simp_all

theorem digitSum_eq (r m : Nat) :
    digitSum r m = (Nat.digits 10 m).sum := by
  induction r generalizing m with
  | zero => rfl
  | succ r ih =>
    change (if m < 10 then m else digitSum r (m/10) + m%10) = _
    split
    · rename_i h
      by_cases he : m = 0
      · simp [he]
      · simp [Nat.digits_of_lt 10 m he h]
    · rw [ih, Nat.digits_def' (by decide : 1 < 10) (show 0 < m by omega),
          List.sum_cons, Nat.add_comm]

theorem read_ofNat (f : Nat → Block) (s : Int)
    (h : ∀ d, readout (f d) = [(d : Int) * s]) (m : Nat) (hm : m ≠ 0) :
    readout (fromNat f m) = (Nat.digits 10 m).reverse.map (fun (d : Nat) => (d : Int) * s) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [fromNat.eq_1]
    split
    · rename_i hl
      rw [Nat.digits_of_lt 10 m hm hl]
      simpa using h m
    · change readout (fromNat f (m/10)) ++ readout (f (m%10)) = _
      rw [ih _ (by omega) (by omega), h,
        Nat.digits_def' (by decide : 1 < 10) (show 0 < m by omega),
        List.reverse_cons, List.map_append]
      rfl

-- In the full mathematical library, the source expression uses the
-- lifted list coercion before multiplying by the sign.
theorem cast_map (v : List Nat) (s : Int) :
    ((do let a ← v; pure (a : Int)) : List Int).map (fun z => z * s) =
    v.map (fun (a : Nat) => (a : Int) * s) := by
  induction v with
  | nil => rfl
  | cons head tail ih =>
    change ((head : Int) * s) :: _ = _ :: _
    exact congrArg (List.cons ((head : Int) * s)) ih

theorem read_decimal (a b : Nat) :
    readout (decimal a b) = sdigits ((a : Int) - b) := by
  unfold decimal sdigits
  simp only [split_eq, cast_map]
  split
  · by_cases hab : a = b
    · subst b
      rw [Nat.sub_self, fromNat.eq_1, dif_pos (by decide), sub_self, if_pos rfl]
      rfl
    · rw [if_neg (by omega), Int.sign_eq_one_of_pos (by omega),
        show ((a : Int) - b).natAbs = a - b by omega]
      exact read_ofNat (fun d => one d 0) 1 (fun d => by simp [readout]) (a-b) (by omega)
  · rw [if_neg (by omega), Int.sign_eq_neg_one_of_neg (by omega),
        show ((a : Int) - b).natAbs = b - a by omega]
    exact read_ofNat (fun d => one 0 d) (-1) (fun d => by simp [readout]) (b-a) (by omega)


theorem fromNat_sums (m : Nat) :
    let p := fromNat (fun d => one d 0) m
    let q := fromNat (fun d => one 0 d) m
    pos p = (Nat.digits 10 m).sum ∧ neg p = 0 ∧
    pos q = 0 ∧ neg q = (Nat.digits 10 m).sum := by
  dsimp only
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [fromNat.eq_1, fromNat.eq_1 (fun d => one 0 d) m]
    by_cases h : m < 10
    · rw [dif_pos h, dif_pos h]
      by_cases hz : m = 0
      · subst m
        simp [pos, neg]
      · rw [Nat.digits_of_lt 10 m hz h]
        simp [pos, neg]
    · have p := ih (m/10) (by omega)
      rw [dif_neg h, dif_neg h, Nat.digits_def' (by decide : 1 < 10)
        (show 0 < m by omega), List.sum_cons]
      obtain ⟨h₁, h₂, h₃, h₄⟩ := p
      simp only [pos, neg] at *
      omega

theorem decimal_sums (a b : Nat) :
    pos (decimal a b) = digitSum 7 (a-b) ∧ neg (decimal a b) = digitSum 7 (b-a) := by
  simp only [decimal, digitSum_eq, split_eq]
  split
  · rename_i h
    obtain ⟨h₁,h₂,_,_⟩ := fromNat_sums (a-b)
    simp [h₁,h₂,Nat.sub_eq_zero_of_le h]
  · have hl : a ≤ b := by omega
    obtain ⟨_,_,h₃,h₄⟩ := fromNat_sums (b-a)
    simp [h₃,h₄,Nat.sub_eq_zero_of_le hl]

theorem emit_sums (q : Block) (a b : Nat) :
    pos (emit q a b) = pNext q a b ∧ neg (emit q a b) = nNext q a b := by
  induction q generalizing a b with
  | one p n => exact decimal_sums (a+n) (b+p)
  | app l r ih jh =>
    have h := ih a b
    have j := jh (a + neg l) (b + pos l)
    exact ⟨congrArg₂ Nat.add h.1 j.1, congrArg₂ Nat.add h.2 j.2⟩

theorem inspect_obs (q : Block) (a b c d k : Nat) :
    inspectNext q a b c d k = observe (emit q a b) c d k := by
  induction q generalizing a b c d k with
  | one => rfl
  | app l r ih jh =>
    obtain ⟨hp,hn⟩ := emit_sums l a b
    simp only [emit, inspectNext, observe, pos, neg] at *
    rw [hp, hn, ih, jh]


-- A block is read before any digit that was appended while reading it.
-- The tail is arbitrary, so the lemma also composes for adjacent blocks.
def start (a b : Nat) (q : List Int) : Int × List Int := ((a : Int) - b, q)

theorem app_data (l r : Block) : readout (app l r) = readout l ++ readout r := rfl
theorem app_pos (l r : Block) : pos (app l r) = pos l + pos r := rfl
theorem app_neg (l r : Block) : neg (app l r) = neg l + neg r := rfl
theorem app_emit (l r : Block) (a b : Nat) :
    emit (app l r) a b = app (emit l a b) (emit r (a + neg l) (b + pos l)) := rfl

theorem advance (q : Block) (a b : Nat) (tail : List Int) :
    step^[(readout q).length] (start a b (readout q ++ tail)) =
    start (a + neg q) (b + pos q) (tail ++ readout (emit q a b)) := by
  induction q generalizing a b tail with
  | one p n =>
    change step (start a b (((p : Int) - n) :: tail)) =
      start (a+n) (b+p) (tail ++ readout (decimal (a+n) (b+p)))
    rw [read_decimal]
    simp only [start, step]
    rw [show (a : Int) - b - (p - (n : Int)) = ((a+n : Nat) : Int) - (b+p : Nat) by omega]
  | app l r ih jh =>
    rw [app_data, List.length_append, Nat.add_comm, Function.iterate_add_apply,
      List.append_assoc, ih, List.append_assoc, jh, app_emit, app_data,
      app_neg, app_pos, Nat.add_assoc, Nat.add_assoc b, List.append_assoc]

def Hits (s : Int × List Int) : Prop := ∃ t : Nat, (step^[t] s).1 = 0

theorem back (s : Int × List Int) (j : Nat) (h : Hits (step^[j] s)) : Hits s := by
  obtain ⟨t,ht⟩ := h
  exact ⟨t+j, by rw [Function.iterate_add_apply, ht]⟩

-- A path in the emission tree chooses the last consumed digit.
-- Even turns go left, odd turns skip the entire left subtree.
theorem observe_hits (q : Block) (a b k : Nat) (tail : List Int)
    (h : observe q a b k = true) : Hits (start a b (readout q ++ tail)) := by
  induction q generalizing a b k tail with
  | one p n =>
    change (a + n == b + p) = true at h
    have he := eq_of_beq h
    refine ⟨1, ?_⟩
    change (a : Int) - b - ((p : Int) - n) = 0
    omega
  | app l r ih jh =>
    change (if k % 2 = 0 then observe l a b (k/2)
      else observe r (a+neg l) (b+pos l) (k/2)) = true at h
    rw [app_data, List.append_assoc]
    split at h
    · exact ih a b _ _ h
    · apply back _ (readout l).length
      rw [advance, List.append_assoc]
      exact jh _ _ _ _ h

theorem one_round (a b : Nat) (q : Block)
    (h : Hits (start (a+neg q) (b+pos q) (readout (emit q a b)))) :
    Hits (start a b (readout q)) := by
  apply back _ (readout q).length
  have he := advance q a b []
  rw [List.append_nil, List.nil_append] at he
  rwa [he]


theorem test_hits (r a b : Nat) (q : Block) (k : Nat) (h : test r a b q k = true) :
    Hits (start a b (readout q)) := by
  induction r generalizing a b q with
  | succ r ih =>
    apply one_round
    exact ih _ _ _ h
  | zero =>
    apply one_round
    apply one_round
    let c := a + neg q
    let d := b + pos q
    change inspectNext (emit q a b) c d (c+nNext q a b) (d+pNext q a b) k = true at h
    obtain ⟨hp,hn⟩ := emit_sums q a b
    rw [inspect_obs, ← hp, ← hn] at h
    have ht := observe_hits _ _ _ _ [] h
    rw [List.append_nil] at ht
    exact ht

theorem reached (n r path : Nat) (h : witness n r path = true) :
    ∃ j : Nat, (state n j).1 = 0 := by
  have h' := test_hits r n 0 (decimal n 0) path h
  rw [read_decimal] at h'
  simp only [start, Nat.cast_zero, sub_zero] at h'
  exact h'


set_option maxHeartbeats 12000000 in
theorem thirteen : witness 13 12 545360 = true := by decide +kernel

theorem starts (n : Nat) (l : 10 < n) (u : n ≤ 20) :
    ∃ j : Nat, (state n j).1 = 0 := by
  interval_cases n
  · exact reached 11 5 42 (by decide +kernel)
  · exact reached 12 1 7 (by decide +kernel)
  · exact reached 13 12 545360 thirteen
  · exact reached 14 8 1728 (by decide +kernel)
  · exact reached 15 1 14 (by decide +kernel)
  · exact reached 16 7 445 (by decide +kernel)
  · exact reached 17 6 202 (by decide +kernel)
  · exact reached 18 3 18 (by decide +kernel)
  · exact ⟨4, by decide +kernel⟩
  · exact ⟨6, by decide +kernel⟩


end
end DigitWaves

theorem OMA.solution : OMA.R_oeis_a208059_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  obtain ⟨j,hj⟩ := DigitWaves.starts n hlo hhi
  refine ⟨0, fun T => ⟨T+j, by omega, ?_⟩⟩
  intro i _ h
  exact False.elim (h j (by omega) hj)

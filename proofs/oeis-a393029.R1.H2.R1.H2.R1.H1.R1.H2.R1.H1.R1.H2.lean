import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402132
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354830
-- The recurrence and the prior C++ check are due to @PythonProgrammer77.
-- Use certified integer checkpoints following @bjquinn.

namespace CubeWindows

-- A checkpoint stores a concrete numeral and a kernel-checked equality
-- to the calculation that produced it. Each later check can use the numeral.
structure Entry (x : ℕ) where
  value : ℕ
  ok : value = x

def save (x : ℕ) : Entry x := ⟨x, rfl⟩

def table (k : ℕ) : ℕ → ℕ :=
  (List.range k).foldl (fun (G : ℕ → ℕ) j b =>
    (List.range (b-1)).foldl (fun (z : ℕ) i =>
      let w := (i+2)^(29-j)
      if w < 1000000000 then z ||| ((G (i+1) <<< w) % 2^1000000000) else z)
      (G b)) (fun _ => 3)

def out : ℕ := (List.range 146).foldl
  (fun z i => z ||| (table 25 63 <<< (i+64)^4)) 0

theorem kept (L : List ℕ) (f : ℕ → ℕ) (x i : ℕ)
    (h : x.testBit i = true ∨ ∃ b ∈ L, (f b).testBit i = true) :
    (L.foldl (fun y b => y ||| f b) x).testBit i = true := by
  induction L generalizing x with
  | nil => simpa using h
  | cons b bs ih =>
    rw [List.foldl_cons]
    apply ih
    rw [Nat.testBit_or,Bool.or_eq_true]
    simpa [or_assoc] using h

theorem row (k b : ℕ) : table (k+1) b =
    (List.range (b-1)).foldl (fun z i => z ||| (if (i+2)^(29-k) < 1000000000
     then (table k (i+1) <<< (i+2)^(29-k)) % 2^1000000000 else 0)) (table k b) := by
  have aux (G : ℕ → ℕ) :
      (fun (z i : ℕ) => if (i+2)^(29-k) < 1000000000
        then z ||| ((G (i+1) <<< (i+2)^(29-k)) % 2^1000000000) else z) =
      (fun z i => z ||| (if (i+2)^(29-k) < 1000000000 then
        (G (i+1) <<< (i+2)^(29-k)) % 2^1000000000 else 0)) := by
    funext z i
    split <;> simp only [Nat.or_zero]
  unfold table
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  dsimp only
  rw [aux]

theorem keep (k b n : ℕ) (h : (table k b).testBit n = true) :
    (table (k+1) b).testBit n = true := by
  rw [row]
  exact kept _ _ _ _ (Or.inl h)

set_option maxHeartbeats 800000 in
theorem take_aux (cut : ℕ) {k b t m : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (hm : (table k (b-1)).testBit m = true)
    (h : m + b^(29-k) < 1000000000) (hc : m + b^(29-k) < cut) :
    ((List.range (t-1)).foldl (fun z i => z ||| (if (i+2)^(29-k) < 1000000000
     then (table k (i+1) <<< (i+2)^(29-k)) % 2^cut else 0)) (table k t)).testBit (m + b^(29-k)) = true := by
  apply kept
  refine Or.inr ⟨b-2,List.mem_range.mpr (by omega),?_⟩
  rw [show b-2+2 = b by omega,show b-2+1 = b-1 by omega,if_pos (by omega)]
  rw [Nat.testBit_mod_two_pow, Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hc,by omega,by simpa using hm⟩

theorem takeTerm {k b t m : ℕ} (hb : 2 ≤ b) (ht : b ≤ t)
    (hm : (table k (b-1)).testBit m = true)
    (h : m + b^(29-k) < 1000000000) :
    (table (k+1) t).testBit (m + b^(29-k)) = true := by
  rw [row]
  exact take_aux 1000000000 hb ht hm h h

-- A lower bound only has to cover indices below the cutoff. Every set bit
-- in that range works for every larger base limit as well. This allows us
-- to group neighboring bases and to discard any number of high bits.
def Covers (e b x : ℕ) : Prop :=
  ∀ n, x.testBit n = true → n < 1000000000 → ∀ t, b ≤ t → (table (30-e) t).testBit n = true

theorem start (e b : ℕ) : Covers e b 3 := by
  intro n h _ t _
  suffices ∀ k, (table k t).testBit n = true from this _
  intro k
  induction k with
  | zero => exact h
  | succ k ih => exact keep _ _ _ ih

theorem addBits {e a b c x y : ℕ} (hx : Covers e a x) (hy : Covers e b y)
    (ha : a ≤ c) (hb : b ≤ c) : Covers e c (x ||| y) := by
  intro n hn hnlt t ht
  rw [Nat.testBit_or,Bool.or_eq_true] at hn
  exact hn.elim (fun h => hx _ h hnlt t (ha.trans ht)) (fun h => hy _ h hnlt t (hb.trans ht))

theorem lower {e a b x : ℕ} (hx : Covers (e+1) a x)
    (he : e ≤ 29) (hb : a ≤ b) : Covers e b x := by
  intro n hn hnlt t ht
  rw [show 30-e = 30-(e+1)+1 by omega]
  exact keep _ _ _ (hx _ hn hnlt _ (by omega))

def clipped (x w width : ℕ) : ℕ :=
  (x % (1 <<< width)) <<< w

theorem shifted {e a b x w width : ℕ} (hx : Covers (e+1) a x)
    (he : e ≤ 29) (h : a < b) (hb : 2 ≤ b)
    (hw : b^e = w) :
    Covers e b (clipped x w width) := by
  intro n hn hnlt t ht
  rw [clipped,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
      Nat.one_shiftLeft, Nat.testBit_mod_two_pow,Bool.and_eq_true,
      decide_eq_true_eq] at hn
  have hh := hx _ hn.2.2 (by omega) (b-1) (by omega)
  have hpow : b^(29-(30-(e+1))) = w := by rwa [show 29-(30-(e+1)) = e by omega]
  have result := takeTerm hb ht hh (by rw [hpow]; omega)
  rw [hpow,Nat.sub_add_cancel hn.1,show 30-(e+1)+1 = 30-e by omega] at result
  exact result

theorem addFour {b v : ℕ} (hb : 64 ≤ b) (hu : b ≤ 209)
    (hv : (table 25 63).testBit v = true) :
    out.testBit (b^4+v) = true := by
  unfold out
  apply kept
  refine Or.inr ⟨b-64,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel hb, Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,by simpa using hv⟩

theorem transfer {e b x : ℕ} (w : Entry x) (h : Covers e b x) : Covers e b w.value := by
  rw [w.ok]
  exact h

theorem plain {e a b x w : ℕ} (hx : Covers (e+1) a x)
    (he : e ≤ 29) (h : a < b) (hb : 2 ≤ b) (hw : b^e = w) :
    Covers e b (x <<< w) := by
  intro n hn hnlt t ht
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hn
  have hh := hx _ hn.2 (by omega) (b-1) (by omega)
  have hpow : b^(29-(30-(e+1))) = w := by rwa [show 29-(30-(e+1)) = e by omega]
  have result := takeTerm hb ht hh (by rw [hpow]; omega)
  rw [hpow,Nat.sub_add_cancel hn.1,show 30-(e+1)+1 = 30-e by omega] at result
  exact result

-- Operations on certified lower bounds. Each inserted term is checked
-- against the current exponent and the strict order of the bases.
structure Cell (e b : ℕ) where
  v : ℕ
  ok : Covers e b v

def init (e : ℕ) : Cell e 1 := ⟨3,start _ _⟩

def combine (c : ℕ) {e a b : ℕ} (x : Cell e a) (y : Cell e b) (ha : a ≤ c := by decide +kernel) (hb : b ≤ c := by decide +kernel) :
    Cell e c := ⟨x.v ||| y.v, addBits x.ok y.ok ha hb⟩

def skip (e b : ℕ) {a : ℕ} (x : Cell (e+1) a) (he : e ≤ 29 := by decide +kernel) (hb : a ≤ b := by decide +kernel) :
    Cell e b := ⟨x.v,lower x.ok he hb⟩

def push (e b w : ℕ) {a : ℕ} (x : Cell (e+1) a)
    (he : e ≤ 29 := by decide +kernel) (h : a < b := by decide +kernel) (hb : 2 ≤ b := by decide +kernel) (hw : b^e = w := by decide +kernel) :
    Cell e b := ⟨x.v <<< w, plain x.ok he h hb hw⟩

def trim (e b w width : ℕ) {a : ℕ} (x : Cell (e+1) a)
    (he : e ≤ 29 := by decide +kernel) (h : a < b := by decide +kernel) (hb : 2 ≤ b := by decide +kernel)
    (hw : b^e = w := by decide +kernel) :
    Cell e b := ⟨clipped x.v w width, shifted x.ok he h hb hw⟩

def cache {e b : ℕ} (x : Cell e b) (f : Entry x.v) :
    Cell e b := ⟨f.value, transfer f x.ok⟩

-- In rEqB, E is the smallest allowed exponent and B the largest base.
-- uEqBiC stores a partial union before inserting base C. Within a row
-- we can use an earlier column of the preceding row when inserting a term.
-- Each size in trim is only a choice of how many low bits to keep.
noncomputable def r28q2 : Cell 28 2 :=
  (combine 2 (skip 28 2 (init 29)) (push 28 2 268435456 (init 29)))
noncomputable def r27q2 : Cell 27 2 :=
  (combine 2 (skip 27 2 r28q2) (push 27 2 134217728 (init 28)))
noncomputable def r26q2 : Cell 26 2 :=
  (combine 2 (skip 26 2 r27q2) (push 26 2 67108864 (init 27)))
noncomputable def r25q2 : Cell 25 2 :=
  (combine 2 (skip 25 2 r26q2) (push 25 2 33554432 (init 26)))
noncomputable def r24q2 : Cell 24 2 :=
  (combine 2 (skip 24 2 r25q2) (push 24 2 16777216 (init 25)))
noncomputable def r23q2 : Cell 23 2 :=
  (combine 2 (skip 23 2 r24q2) (push 23 2 8388608 (init 24)))
noncomputable def r22q2 : Cell 22 2 :=
  (combine 2 (skip 22 2 r23q2) (push 22 2 4194304 (init 23)))
noncomputable def r21q2 : Cell 21 2 :=
  (combine 2 (skip 21 2 r22q2) (push 21 2 2097152 (init 22)))
noncomputable def r20q2 : Cell 20 2 :=
  (combine 2 (skip 20 2 r21q2) (push 20 2 1048576 (init 21)))
noncomputable def r19q2 : Cell 19 2 :=
  (combine 2 (skip 19 2 r20q2) (push 19 2 524288 (init 20)))
noncomputable def r18q2 : Cell 18 2 :=
  (combine 2 (skip 18 2 r19q2) (push 18 2 262144 (init 19)))
noncomputable def r17q2 : Cell 17 2 :=
  (combine 2 (skip 17 2 r18q2) (push 17 2 131072 (init 18)))
noncomputable def r17q3 : Cell 17 3 :=
  (combine 3 r17q2 (trim 17 3 129140163 170859837 r18q2))
noncomputable def r16q2 : Cell 16 2 :=
  (combine 2 (skip 16 2 r17q2) (push 16 2 65536 (init 17)))
noncomputable def r16q3 : Cell 16 3 :=
  (combine 3 (combine 3 r16q2 (skip 16 3 r17q3)) (trim 16 3 43046721 256953279 r17q2))
noncomputable def r15q2 : Cell 15 2 :=
  (combine 2 (skip 15 2 r16q2) (push 15 2 32768 (init 16)))
noncomputable def r15q3 : Cell 15 3 :=
  (combine 3 (combine 3 r15q2 (skip 15 3 r16q3)) (push 15 3 14348907 r16q2))
noncomputable def r14q2 : Cell 14 2 :=
  (combine 2 (skip 14 2 r15q2) (push 14 2 16384 (init 15)))
noncomputable def r14q3 : Cell 14 3 :=
  (combine 3 (combine 3 r14q2 (skip 14 3 r15q3)) (push 14 3 4782969 r15q2))
noncomputable def r14q4 : Cell 14 4 :=
  (combine 4 r14q3 (trim 14 4 268435456 31564544 r15q3))
noncomputable def r13q2 : Cell 13 2 :=
  (combine 2 (skip 13 2 r14q2) (push 13 2 8192 (init 14)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE13B2 : Cell 13 2 := cache r13q2 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, r13q2, r14q2, r15q2, r16q2, r17q2, r18q2, r19q2, r20q2, r21q2, r22q2, r23q2, r24q2, r25q2, r26q2, r27q2, r28q2]
  exact save _)

noncomputable def r13q3 : Cell 13 3 :=
  (combine 3 (combine 3 markE13B2 (skip 13 3 r14q3)) (push 13 3 1594323 r14q2))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE13B3 : Cell 13 3 := cache r13q3 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE13B2, r13q3, r14q2, r14q3, r15q2, r15q3, r16q2, r16q3, r17q2, r17q3, r18q2, r19q2, r20q2, r21q2, r22q2, r23q2, r24q2, r25q2, r26q2, r27q2, r28q2]
  exact save _)

noncomputable def r13q4 : Cell 13 4 :=
  (combine 4 (combine 4 markE13B3 (skip 13 4 r14q4)) (push 13 4 67108864 r14q3))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE13B4 : Cell 13 4 := cache r13q4 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE13B3, r13q4, r14q2, r14q3, r14q4, r15q2, r15q3, r16q2, r16q3, r17q2, r17q3, r18q2, r19q2, r20q2, r21q2, r22q2, r23q2, r24q2, r25q2, r26q2, r27q2, r28q2]
  exact save _)

noncomputable def r12q2 : Cell 12 2 :=
  (combine 2 (skip 12 2 markE13B2) (push 12 2 4096 (init 13)))
noncomputable def r12q3 : Cell 12 3 :=
  (combine 3 (combine 3 r12q2 (skip 12 3 markE13B3)) (push 12 3 531441 markE13B2))
noncomputable def r12q4 : Cell 12 4 :=
  (combine 4 (combine 4 r12q3 (skip 12 4 markE13B4)) (push 12 4 16777216 markE13B3))
noncomputable def r12q5 : Cell 12 5 :=
  (combine 5 r12q4 (trim 12 5 244140625 255859375 markE13B4))
noncomputable def r11q2 : Cell 11 2 :=
  (combine 2 (skip 11 2 r12q2) (push 11 2 2048 (init 12)))
noncomputable def r11q3 : Cell 11 3 :=
  (combine 3 (combine 3 r11q2 (skip 11 3 r12q3)) (push 11 3 177147 r12q2))
noncomputable def r11q4 : Cell 11 4 :=
  (combine 4 (combine 4 r11q3 (skip 11 4 r12q4)) (push 11 4 4194304 r12q3))
noncomputable def r11q5 : Cell 11 5 :=
  (combine 5 (combine 5 r11q4 (skip 11 5 r12q5)) (push 11 5 48828125 r12q4))
noncomputable def r11q6 : Cell 11 6 :=
  (combine 6 r11q5 (trim 11 6 362797056 237202944 r12q5))
noncomputable def r10q2 : Cell 10 2 :=
  (combine 2 (skip 10 2 r11q2) (push 10 2 1024 (init 11)))
noncomputable def r10q3 : Cell 10 3 :=
  (combine 3 (combine 3 r10q2 (skip 10 3 r11q3)) (push 10 3 59049 r11q2))
noncomputable def r10q4 : Cell 10 4 :=
  (combine 4 (combine 4 r10q3 (skip 10 4 r11q4)) (push 10 4 1048576 r11q3))
noncomputable def r10q5 : Cell 10 5 :=
  (combine 5 (combine 5 r10q4 (skip 10 5 r11q5)) (push 10 5 9765625 r11q4))
noncomputable def r10q6 : Cell 10 6 :=
  (combine 6 (combine 6 r10q5 (skip 10 6 r11q6)) (push 10 6 60466176 r11q5))
noncomputable def r10q7 : Cell 10 7 :=
  (combine 7 r10q6 (trim 10 7 282475249 417524751 r11q6))
noncomputable def r9q2 : Cell 9 2 :=
  (combine 2 (skip 9 2 r10q2) (push 9 2 512 (init 10)))
noncomputable def r9q3 : Cell 9 3 :=
  (combine 3 (combine 3 r9q2 (skip 9 3 r10q3)) (push 9 3 19683 r10q2))
noncomputable def r9q4 : Cell 9 4 :=
  (combine 4 (combine 4 r9q3 (skip 9 4 r10q4)) (push 9 4 262144 r10q3))
noncomputable def r9q5 : Cell 9 5 :=
  (combine 5 (combine 5 r9q4 (skip 9 5 r10q5)) (push 9 5 1953125 r10q4))
noncomputable def r9q6 : Cell 9 6 :=
  (combine 6 (combine 6 r9q5 (skip 9 6 r10q6)) (push 9 6 10077696 r10q5))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE9B6 : Cell 9 6 := cache r9q6 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE13B2, markE13B3, markE13B4, r10q2, r10q3, r10q4, r10q5, r10q6, r11q2, r11q3, r11q4, r11q5, r11q6, r12q2, r12q3, r12q4, r12q5, r9q2, r9q3, r9q4, r9q5, r9q6]
  exact save _)

noncomputable def r9q7 : Cell 9 7 :=
  (combine 7 (combine 7 markE9B6 (skip 9 7 r10q7)) (push 9 7 40353607 r10q6))
noncomputable def r9q8 : Cell 9 8 :=
  (combine 8 r9q7 (trim 9 8 134217728 665782272 r10q7))
noncomputable def r9q9 : Cell 9 9 :=
  (combine 9 r9q8 (trim 9 9 387420489 412579511 r10q7))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE9B9 : Cell 9 9 := cache r9q9 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE13B2, markE13B3, markE13B4, markE9B6, r10q2, r10q3, r10q4, r10q5, r10q6, r10q7, r11q2, r11q3, r11q4, r11q5, r11q6, r12q2, r12q3, r12q4, r12q5, r9q7, r9q8, r9q9]
  exact save _)

noncomputable def r8q6 : Cell 8 6 :=
  (combine 6 (combine 6 (combine 6 (combine 6 (combine 6 (skip 8 6 markE9B6) (push 8 2 256 (init 9))) (push 8 3 6561 r9q2)) (push 8 4 65536 r9q3)) (push 8 5 390625 r9q4)) (push 8 6 1679616 r9q5))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE8B6 : Cell 8 6 := cache r8q6 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE13B2, markE13B3, markE13B4, markE9B6, r10q2, r10q3, r10q4, r10q5, r11q2, r11q3, r11q4, r11q5, r12q2, r12q3, r12q4, r12q5, r8q6, r9q2, r9q3, r9q4, r9q5]
  exact save _)

noncomputable def r8q9 : Cell 8 9 :=
  (combine 9 (combine 9 (combine 9 (combine 9 markE8B6 (skip 8 9 markE9B9)) (push 8 7 5764801 markE9B6)) (push 8 8 16777216 r9q7)) (push 8 9 43046721 r9q8))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE8B9 : Cell 8 9 := cache r8q9 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE13B2, markE13B3, markE13B4, markE8B6, markE9B6, markE9B9, r10q2, r10q3, r10q4, r10q5, r10q6, r10q7, r11q2, r11q3, r11q4, r11q5, r11q6, r12q2, r12q3, r12q4, r12q5, r8q9, r9q7, r9q8]
  exact save _)

noncomputable def r8q11 : Cell 8 11 :=
  (combine 11 (combine 11 markE8B9 (push 8 10 100000000 markE9B9)) (trim 8 11 214358881 705641119 markE9B9))
noncomputable def r8q13 : Cell 8 13 :=
  (combine 13 (combine 13 r8q11 (trim 8 12 429981696 490018304 markE9B9)) (trim 8 13 815730721 104269279 markE9B9))
noncomputable def r7q10 : Cell 7 10 :=
  (combine 10 (combine 10 (combine 10 (combine 10 (skip 7 10 markE8B9) (push 7 7 823543 markE8B6)) (push 7 8 2097152 markE8B6)) (push 7 9 4782969 markE8B6)) (push 7 10 10000000 markE8B9))
noncomputable def r7q13 : Cell 7 13 :=
  (combine 13 (combine 13 (combine 13 (combine 13 r7q10 (skip 7 13 r8q13)) (push 7 11 19487171 markE8B9)) (push 7 12 35831808 r8q11)) (push 7 13 62748517 r8q11))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE7B13 : Cell 7 13 := cache r7q13 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE8B6, markE8B9, markE9B9, r7q10, r7q13, r8q11, r8q13]
  exact save _)

noncomputable def r7q16 : Cell 7 16 :=
  (combine 16 (combine 16 (combine 16 markE7B13 (trim 7 14 105413504 884586496 r8q13)) (trim 7 15 170859375 819140625 r8q13)) (trim 7 16 268435456 721564544 r8q13))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE7B16 : Cell 7 16 := cache r7q16 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE7B13, markE8B9, markE9B9, r7q16, r8q11, r8q13]
  exact save _)

noncomputable def r7q19 : Cell 7 19 :=
  (combine 19 (combine 19 (combine 19 markE7B16 (trim 7 17 410338673 579661327 r8q13)) (trim 7 18 612220032 377779968 r8q13)) (trim 7 19 893871739 96128261 r8q13))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE7B19 : Cell 7 19 := cache r7q19 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE7B16, markE8B9, markE9B9, r7q19, r8q11, r8q13]
  exact save _)

noncomputable def u6q21i19 : Cell 6 21 :=
  (combine 21 (combine 21 (combine 21 (combine 21 (combine 21 (combine 21 (combine 21 (combine 21 (skip 6 21 markE7B19) (push 6 11 1771561 r7q10)) (push 6 12 2985984 r7q10)) (push 6 13 4826809 r7q10)) (push 6 14 7529536 markE7B13)) (push 6 15 11390625 markE7B13)) (push 6 16 16777216 markE7B13)) (push 6 17 24137569 markE7B16)) (push 6 18 34012224 markE7B16))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE6B21I19 : Cell 6 21 := cache u6q21i19 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE7B13, markE7B16, markE7B19, markE8B6, markE8B9, r7q10, u6q21i19]
  exact save _)

noncomputable def r6q21 : Cell 6 21 :=
  (combine 21 (combine 21 (combine 21 markE6B21I19 (push 6 19 47045881 markE7B16)) (push 6 20 64000000 markE7B19)) (trim 6 21 85766121 914233879 markE7B19))
noncomputable def r6q24 : Cell 6 24 :=
  (combine 24 (combine 24 (combine 24 r6q21 (trim 6 22 113379904 886620096 markE7B19)) (trim 6 23 148035889 851964111 markE7B19)) (trim 6 24 191102976 808897024 markE7B19))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE6B24 : Cell 6 24 := cache r6q24 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE6B21I19, markE7B16, markE7B19, r6q21, r6q24]
  exact save _)

noncomputable def r6q27 : Cell 6 27 :=
  (combine 27 (combine 27 (combine 27 markE6B24 (trim 6 25 244140625 755859375 markE7B19)) (trim 6 26 308915776 691084224 markE7B19)) (trim 6 27 387420489 612579511 markE7B19))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE6B27 : Cell 6 27 := cache r6q27 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE6B24, markE7B19, r6q27]
  exact save _)

noncomputable def r6q31 : Cell 6 31 :=
  (combine 31 (combine 31 (combine 31 (combine 31 markE6B27 (trim 6 28 481890304 518109696 markE7B19)) (trim 6 29 594823321 405176679 markE7B19)) (trim 6 30 729000000 271000000 markE7B19)) (trim 6 31 887503681 112496319 markE7B19))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE6B31 : Cell 6 31 := cache r6q31 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE6B27, markE7B19, r6q31]
  exact save _)

noncomputable def u5q63i29 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 (skip 5 63 markE6B31) (push 5 22 5153632 r6q21)) (push 5 23 6436343 r6q21)) (push 5 24 7962624 r6q21)) (push 5 25 9765625 markE6B24)) (push 5 26 11881376 markE6B24)) (push 5 27 14348907 markE6B24)) (push 5 28 17210368 markE6B27))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I29 : Cell 5 63 := cache u5q63i29 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE6B21I19, markE6B24, markE6B27, markE6B31, markE7B16, markE7B19, r6q21, u5q63i29]
  exact save _)

noncomputable def u5q63i34 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I29 (trim 5 29 20511149 979488851 markE6B27)) (trim 5 30 24300000 975700000 markE6B27)) (trim 5 31 28629151 971370849 markE6B27)) (trim 5 32 33554432 966445568 markE6B31)) (trim 5 33 39135393 960864607 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I34 : Cell 5 63 := cache u5q63i34 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I29, markE6B27, markE6B31, u5q63i34]
  exact save _)

noncomputable def u5q63i38 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I34 (trim 5 34 45435424 954564576 markE6B31)) (trim 5 35 52521875 947478125 markE6B31)) (trim 5 36 60466176 939533824 markE6B31)) (trim 5 37 69343957 930656043 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I38 : Cell 5 63 := cache u5q63i38 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I34, markE6B31, u5q63i38]
  exact save _)

noncomputable def u5q63i44 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I38 (trim 5 38 79235168 920764832 markE6B31)) (trim 5 39 90224199 920764832 markE6B31)) (trim 5 40 102400000 920764832 markE6B31)) (trim 5 41 115856201 920764832 markE6B31)) (trim 5 42 130691232 920764832 markE6B31)) (trim 5 43 147008443 920764832 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I44 : Cell 5 63 := cache u5q63i44 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I38, markE6B31, u5q63i44]
  exact save _)

noncomputable def u5q63i50 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I44 (trim 5 44 164916224 835083776 markE6B31)) (trim 5 45 184528125 835083776 markE6B31)) (trim 5 46 205962976 835083776 markE6B31)) (trim 5 47 229345007 835083776 markE6B31)) (trim 5 48 254803968 745196032 markE6B31)) (trim 5 49 282475249 745196032 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I50 : Cell 5 63 := cache u5q63i50 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I44, markE6B31, u5q63i50]
  exact save _)

noncomputable def u5q63i54 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I50 (trim 5 50 312500000 745196032 markE6B31)) (trim 5 51 345025251 654974749 markE6B31)) (trim 5 52 380204032 654974749 markE6B31)) (trim 5 53 418195493 619795968 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I54 : Cell 5 63 := cache u5q63i54 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I50, markE6B31, u5q63i54]
  exact save _)

noncomputable def u5q63i59 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I54 (trim 5 54 459165024 540834976 markE6B31)) (trim 5 55 503284375 540834976 markE6B31)) (trim 5 56 550731776 449268224 markE6B31)) (trim 5 57 601692057 449268224 markE6B31)) (trim 5 58 656356768 343643232 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63I59 : Cell 5 63 := cache u5q63i59 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I54, markE6B31, u5q63i59]
  exact save _)

noncomputable def r5q63 : Cell 5 63 :=
  (combine 63 (combine 63 (combine 63 (combine 63 (combine 63 markE5B63I59 (trim 5 59 714924299 343643232 markE6B31)) (trim 5 60 777600000 222400000 markE6B31)) (trim 5 61 844596301 222400000 markE6B31)) (trim 5 62 916132832 83867168 markE6B31)) (trim 5 63 992436543 7563457 markE6B31))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def markE5B63 : Cell 5 63 := cache r5q63 (by
  dsimp only [Nat.reduceOr, Nat.reduceShiftLeft, Nat.reduceMod,
    clipped, id, save, combine, init, skip, push, trim, cache, markE5B63I59, markE6B31, r5q63]
  exact save _)



-- A base-64 digit records a base. Zero skips the exponent.
def checkDigits : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, n, _ => decide (n ≤ 1)
  | k+1, t, n, d =>
    let b := d % 64
    if b = 0 then checkDigits k t n (d / 64)
    else decide (2 ≤ b ∧ b ≤ t ∧ b^(29-k) ≤ n) &&
         checkDigits k (b-1) (n-b^(29-k)) (d / 64)

theorem digitsOK (k t n d : ℕ) (hn : n < 1000000000)
    (h : checkDigits k t n d = true) : (table k t).testBit n = true := by
  induction k generalizing t n d with
  | zero =>
    simp only [checkDigits,decide_eq_true_eq] at h
    change Nat.testBit 3 n = true
    interval_cases n <;> decide
  | succ k ih =>
    simp only [checkDigits] at h
    split at h
    · exact keep _ _ _ (ih _ _ _ hn h)
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    have eq := Nat.sub_add_cancel h.1.2.2
    have a := ih _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hn) h.2
    have r := takeTerm h.1.1 h.1.2.1 a (by rwa [eq])
    rwa [eq] at r

-- The low byte gives the fourth-power base.
def extraOK (n d : ℕ) : Bool :=
  let b := d % 256
  decide (64 ≤ b ∧ b ≤ 209 ∧ b^4 ≤ n ∧ n-b^4 < 1000000000) &&
    checkDigits 25 63 (n-b^4) (d / 256)

theorem extraBit (n d : ℕ) (h : extraOK n d = true) :
    out.testBit n = true := by
  simp only [extraOK,Bool.and_eq_true,decide_eq_true_eq] at h
  have r := addFour h.1.1 h.1.2.1 (digitsOK _ _ _ _ h.1.2.2.2 h.2)
  rwa [Nat.add_sub_of_le h.1.2.2.1] at r

def fill (lo : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  xs.foldl (fun v p => v ||| (1 <<< (p.1-lo))) 0

theorem filled (lo n : ℕ) (xs : List (ℕ × ℕ))
    (h : xs.all (fun p => decide (lo ≤ p.1) && extraOK p.1 p.2) = true)
    (hn : (fill lo xs).testBit n = true) : out.testBit (lo+n) = true := by
  have aux (v : ℕ) (hv : v.testBit n = true → out.testBit (lo+n) = true)
      (h' : (xs.foldl (fun z p => z ||| (1 <<< (p.1-lo))) v).testBit n = true) :
      out.testBit (lo+n) = true := by
    clear hn
    induction xs generalizing v with
    | nil => exact hv h'
    | cons p ps ih =>
      rw [List.all_cons,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
      apply ih h.2 _ _ h'
      intro hh
      rw [Nat.testBit_or,Bool.or_eq_true] at hh
      rcases hh with h₀ | h₀
      · exact hv h₀
      rw [Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h₀
      rw [show lo+n = p.1 by omega]
      exact extraBit p.1 p.2 h.1.2
  exact aux 0 (by simp) hn

-- A small window in the seed mask is enough for each translation.
structure Piece (s : ℕ) where
  off : ℕ
  v : ℕ
  ok : ∀ n, v.testBit n = true →
    off+n < 1000000000 ∧ s.testBit (off+n) = true

def piece (s off width : ℕ) (h : off + width ≤ 1000000000)
    (p : Entry ((s >>> off) % (1 <<< width))) : Piece s := by
  refine ⟨off,p.value,?_⟩
  intro n hn
  rw [p.ok,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at hn
  exact ⟨by omega,hn.2⟩

def slide {s : ℕ} (p : Piece s) (b lo : ℕ) : ℕ :=
  let a := b^4 + p.off
  if a ≤ lo then p.v >>> (lo-a) else p.v <<< (a-lo)

theorem slide_bit {s b lo n : ℕ} (hs : Covers 5 63 s) (p : Piece s)
    (hb : 64 ≤ b) (hu : b ≤ 209)
    (h : (slide p b lo).testBit n = true) : out.testBit (lo+n) = true := by
  simp only [slide] at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨hl, ht⟩ := p.ok _ h
    have hh := addFour hb hu (hs _ ht hl 63 le_rfl)
    rwa [show b^4+(p.off+(lo-(b^4+p.off)+n)) = lo+n by omega] at hh
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl, ht⟩ := p.ok _ h.2
    have hh := addFour hb hu (hs _ ht hl 63 le_rfl)
    rwa [show b^4+(p.off+(n-(b^4+p.off-lo))) = lo+n by omega] at hh

def draw {s : ℕ} (f : ℕ → Piece s) (stride lo width i : ℕ) : ℕ :=
  let b := i+64
  let w := b^4
  if lo < w+1000000000 ∧ w < lo+width then
    slide (f ((lo-w)/stride)) b lo
  else 0

def block {s : ℕ} (f : ℕ → Piece s) (stride lo width : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (List.range 146).foldl (fun v i => v ||| draw f stride lo width i) (fill lo xs)

theorem unionHits (L : List ℕ) (f : ℕ → ℕ) (x i : ℕ)
    (h : (L.foldl (fun y b => y ||| f b) x).testBit i = true) :
    x.testBit i = true ∨ ∃ b ∈ L, (f b).testBit i = true := by
  induction L generalizing x with
  | nil => exact .inl h
  | cons b bs ih =>
    rw [List.foldl_cons] at h
    have hh := ih _ h
    rw [Nat.testBit_or,Bool.or_eq_true] at hh
    simpa [or_assoc] using hh

def Complete (lo width : ℕ) : Prop :=
  ∀ n, lo ≤ n → n < lo+width → out.testBit n = true

theorem certify {s : ℕ} (hs : Covers 5 63 s) (f : ℕ → Piece s) (stride lo width : ℕ)
    (xs : List (ℕ × ℕ))
    (extra : xs.all (fun p => decide (lo ≤ p.1) && extraOK p.1 p.2) = true)
    (eq : block f stride lo width xs % (1 <<< width) = (1 <<< width)-1) :
    Complete lo width := by
  intro n hl hu
  have ht := congrArg (fun x => x.testBit (n-lo)) eq
  simp only [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show n-lo < width by omega),Bool.true_and] at ht
  rw [← Nat.add_sub_of_le hl]
  rcases unionHits (List.range 146) (draw f stride lo width) (fill lo xs) _ ht with h|⟨i,hi,h⟩
  · exact filled lo _ xs extra h
  rw [List.mem_range] at hi
  simp only [draw] at h
  split at h
  · exact slide_bit hs _ (by omega) (by omega) h
  · simp at h

theorem splice (lo a b : ℕ) (left : Complete lo a) (right : Complete (lo+a) b) :
    Complete lo (a+b) := by
  intro n hl hu
  by_cases h : n < lo+a
  · exact left n hl h
  exact right n (by omega) (by omega)


noncomputable def seed := markE5B63.v

-- Consecutive seed windows overlap by 25 million positions. After the
-- fourth-power shift a single one suffices for any one output window.
noncomputable def part0 : Piece seed :=
  piece seed 0 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part1 : Piece seed :=
  piece seed 25000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part2 : Piece seed :=
  piece seed 50000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part3 : Piece seed :=
  piece seed 75000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part4 : Piece seed :=
  piece seed 100000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part5 : Piece seed :=
  piece seed 125000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part6 : Piece seed :=
  piece seed 150000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part7 : Piece seed :=
  piece seed 175000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part8 : Piece seed :=
  piece seed 200000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part9 : Piece seed :=
  piece seed 225000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part10 : Piece seed :=
  piece seed 250000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part11 : Piece seed :=
  piece seed 275000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part12 : Piece seed :=
  piece seed 300000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part13 : Piece seed :=
  piece seed 325000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part14 : Piece seed :=
  piece seed 350000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part15 : Piece seed :=
  piece seed 375000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part16 : Piece seed :=
  piece seed 400000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part17 : Piece seed :=
  piece seed 425000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part18 : Piece seed :=
  piece seed 450000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part19 : Piece seed :=
  piece seed 475000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part20 : Piece seed :=
  piece seed 500000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part21 : Piece seed :=
  piece seed 525000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part22 : Piece seed :=
  piece seed 550000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part23 : Piece seed :=
  piece seed 575000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part24 : Piece seed :=
  piece seed 600000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part25 : Piece seed :=
  piece seed 625000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part26 : Piece seed :=
  piece seed 650000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part27 : Piece seed :=
  piece seed 675000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part28 : Piece seed :=
  piece seed 700000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part29 : Piece seed :=
  piece seed 725000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part30 : Piece seed :=
  piece seed 750000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part31 : Piece seed :=
  piece seed 775000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part32 : Piece seed :=
  piece seed 800000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part33 : Piece seed :=
  piece seed 825000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part34 : Piece seed :=
  piece seed 850000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part35 : Piece seed :=
  piece seed 875000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part36 : Piece seed :=
  piece seed 900000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part37 : Piece seed :=
  piece seed 925000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part38 : Piece seed :=
  piece seed 950000000 50000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part39 : Piece seed :=
  piece seed 975000000 25000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)

-- Choosing any sound piece is safe. The final equality checks sufficiency.
noncomputable def pick : ℕ → Piece seed
  | 0 => part0
  | 1 => part1
  | 2 => part2
  | 3 => part3
  | 4 => part4
  | 5 => part5
  | 6 => part6
  | 7 => part7
  | 8 => part8
  | 9 => part9
  | 10 => part10
  | 11 => part11
  | 12 => part12
  | 13 => part13
  | 14 => part14
  | 15 => part15
  | 16 => part16
  | 17 => part17
  | 18 => part18
  | 19 => part19
  | 20 => part20
  | 21 => part21
  | 22 => part22
  | 23 => part23
  | 24 => part24
  | 25 => part25
  | 26 => part26
  | 27 => part27
  | 28 => part28
  | 29 => part29
  | 30 => part30
  | 31 => part31
  | 32 => part32
  | 33 => part33
  | 34 => part34
  | 35 => part35
  | 36 => part36
  | 37 => part37
  | 38 => part38
  | _ => part39

-- Explicit representations for the remaining positions, grouped by window.
-- The second component gives the fourth-power base in its low byte, then
-- bases for exponents 5 through 29 in six-bit digits, least exponent first.
noncomputable def xs16 : List (ℕ × ℕ) :=
  [(1415420728, 2787593149816327892691964787458766392150717),
   (1424316751, 154742504910673380471120065)]

noncomputable def xs21 : List (ℕ × ℕ) :=
  [(1525568473, 178405961588244985132285760016244964510044860),
   (1549701649, 2417851639283156372496323)]

noncomputable def xs22 : List (ℕ × ℕ) :=
  [(1566880856, 2417865474287343696598469)]

noncomputable def xs25 : List (ℕ × ℕ) :=
  [(1631115384, 9903520314286490268003980744),
   (1637847664, 9903520314283096375921169352)]

noncomputable def xs26 : List (ℕ × ℕ) :=
  [(1655551280, 590295810372212678839),
   (1669496159, 166153499473171152510842087727864764)]

noncomputable def xs27 : List (ℕ × ℕ) :=
  [(1676869776, 154742518745800980415502529),
   (1682254342, 2251813178004170),
   (1684112279, 9903577001127580734884832190),
   (1686352576, 2417851642678701606475210),
   (1688205288, 9226839346781574343),
   (1689583905, 37778931864086748811465),
   (1691142646, 680564733841876927812192930419244717257)]

noncomputable def xs28 : List (ℕ × ℕ) :=
  [(1700307176, 147494292265670085),
   (1703175619, 166153499473114497948105706720886986),
   (1704422903, 40564819207303561525676949678277),
   (1705543887, 154799173596802929986333618),
   (1706119361, 11417981541647679048466287755812134972701300661),
   (1707018638, 2596148429267413814319704737819072),
   (1709278351, 43556142965880123323312165924048923324607),
   (1717102782, 154799173312971970374292679),
   (1718237229, 633828926891579175785223919292),
   (1718437417, 10633823966279383651628338909595832261),
   (1718589261, 166153499473114498236264314651776709),
   (1719315207, 2787593149816327892691978619140199987484871),
   (1719885641, 166153499473115369556691420600065482),
   (1722390649, 2596148429267413814265261532091850)]

noncomputable def xs29 : List (ℕ × ℕ) :=
  [(1726782111, 9903520314283043574265390022),
   (1728583229, 10633823966279326983236086008025113793),
   (1729612255, 633828926891573616684556293059),
   (1738362831, 2417851855472409542921164),
   (1739161560, 633825300999846648063191054009),
   (1740637927, 633825300114336504709879387072),
   (1741865705, 37792771424633552715977),
   (1748585431, 9903576982680836656813053131)]

noncomputable def xs30 : List (ℕ × ℕ) :=
  [(1750180384, 680564733841876926927037534880487658436),
   (1753954767, 824979985868),
   (1754678600, 40564819207303345353418960262333),
   (1760530630, 158369282369516422231857093),
   (1762168527, 178405961588244985135912523640101148661130941),
   (1763118848, 40564819208207231413059867120566),
   (1764022968, 37779148106129501074624),
   (1769008414, 40564819208207231309430963506873),
   (1769091632, 10633823966279326983452258763897048005),
   (1771014343, 38664381207994764005061),
   (1773072447, 2417851639282061230249414),
   (1773076699, 154743390354459841324508618),
   (1774491101, 37792771426012777140939)]

noncomputable def xs31 : List (ℕ × ℕ) :=
  [(1775991806, 43556142965880123323311954254887442028487),
   (1776332633, 680564733841876927830639674475652797378),
   (1781315863, 633825300128237990864095498945),
   (1783364656, 144187206758773438),
   (1787812055, 154743390354389996577971651),
   (1789981502, 166153499473115369556761789337823945),
   (1791998230, 37792771424633956248776),
   (1794374586, 40564819208207231395497812121537),
   (1796942719, 633825356782800813556150505411),
   (1797481627, 154742518750322180267089354),
   (1797712871, 633825300114119205997730075337),
   (1798443729, 43556142965880123323311953128966320138952),
   (1798747223, 2596148429267414036067556060829893),
   (1799867375, 2418737371176546955717063)]

noncomputable def xs32 : List (ℕ × ℕ) :=
  [(1800478952, 680564733841876926926749216264178324427),
   (1800642048, 40564819263990185386403960168643),
   (1800723118, 43556142965880355437069315830463071494329),
   (1800982990, 633825356782517086745131214280),
   (1802576792, 2596148429267414030526021282097095),
   (1803640057, 166153499476741261576412980566824386),
   (1804750064, 2596148429324082212147671086766023),
   (1805500743, 43556142965880123379980347617720098116551),
   (1806292136, 604130938782737396930),
   (1807376429, 37778931933352223050701),
   (1807840456, 178405961588244985132285746184634991114358724),
   (1809092120, 154742504915266019073923523),
   (1809227943, 9223372054041146817),
   (1809849182, 43556142965880123323311949751279223542732),
   (1814547453, 147564657246392013),
   (1815153312, 10633823966511440740596466963128176062),
   (1816962526, 9907147110188631561066258112),
   (1818742143, 2596148429268299258068772930687180),
   (1819269615, 232113757366008827798150076),
   (1820079088, 148618788106014414),
   (1820442096, 590295880727928368580),
   (1821432609, 154799173308554961108573130),
   (1821977123, 40564819207303557022081741755594),
   (1823823631, 154742518750322184575783878)]

noncomputable def xs33 : List (ℕ × ℕ) :=
  [(1825341689, 2417851933090783786455744),
   (1825574888, 9511690374415053505),
   (1825576480, 154742518751361739129065921),
   (1828702904, 633825300114330874935738925244),
   (1829831279, 2417851642606958075393219),
   (1830355679, 178405961588244985132286631624903551708516804),
   (1830692301, 9907147092030117837265102776),
   (1831444806, 2787593149816327892691964787458762509445559),
   (1832733127, 10633823966279327868674172050981523147),
   (1834124798, 680564733841876926940872608848567079871),
   (1834825183, 10633823966279326983233835556770157515),
   (1835195560, 35184650137544),
   (1835590904, 680564733841876926926965388775773965772),
   (1835685256, 680564733841876926945195958959199116485),
   (1836058166, 680564733841876983595435327666434232008),
   (1837893248, 9903521200020617613418927300),
   (1838100887, 633825356782517000433467417545),
   (1838649263, 590295882411815425474),
   (1838895567, 10633823966279326983233835311550174669),
   (1839355849, 680564733841876926926752682174073530307),
   (1839514319, 154742519034048957328285641),
   (1839962823, 43556142965880126950089408595154538094276),
   (1840466382, 680564733841876927812197434031958315465),
   (1842634657, 178405961588244985132285746397431443065378246),
   (1842639888, 178405961588244985132285760304564963753946294),
   (1842773336, 9903520314283043328769394894),
   (1843686874, 9439615187720212431),
   (1844760926, 37792766992756057035982),
   (1845665167, 2323569331672013),
   (1845806823, 633828926891573632596813447370),
   (1846040472, 178405961588244985132285746184652582771987396),
   (1846212777, 38664380083495020531404),
   (1846761056, 43556142965880123323325789402561512657608),
   (1846922289, 10633823966279326983233835556360330446),
   (1848141944, 2596148429267414030439156178739657),
   (1849227561, 633825300114335378539524958658),
   (1849646158, 178405961588244985132285746397361353493992388)]

noncomputable def xs34 : List (ℕ × ℕ) :=
  [(1850372248, 633825300127954263803434357452),
   (1851415352, 2417851639230083531746250),
   (1855267346, 3377700403350988),
   (1855809170, 154742519033960987954092742),
   (1856246102, 2596148429267413814318025202279116),
   (1856363334, 680564733841876927812197434027471574732),
   (1856405919, 680564733842109040684115225069548198078),
   (1857140670, 37778931862957167321803),
   (1857644943, 10135634071649052121731833532),
   (1857711078, 43556142965880123379980347616071296168897),
   (1857828743, 43556142965880123323312170429048709913036),
   (1858692921, 2305951173661135),
   (1858708776, 9903520314571273979807553484),
   (1858756359, 9903576982680837760230855372),
   (1859392303, 2252921346752718),
   (1859407193, 680564733841876926940584274044646514125),
   (1859589579, 2596148429267427649323303723752143),
   (1861531434, 633825300127949830547177477327),
   (1862426178, 11417981541647679048466287755595962465864870074),
   (1863015176, 216260773791407561),
   (1864102973, 633825300999558417935677905097),
   (1864194728, 2417865474357717473693125),
   (1865216886, 9439544819304230091),
   (1865330105, 144167986655518666),
   (1865530024, 2596148429267427649412948687851972),
   (1867175944, 166153499473114498236352305512523719),
   (1868022647, 9223424843487353806),
   (1869084063, 2253204814702022),
   (1869729720, 2596148429268299258068747768092107),
   (1871975120, 9903520328122691815044535757),
   (1872112520, 9439544819652531147),
   (1872155089, 178405961588244985132342414579053346349670338),
   (1873060198, 166153499473171152510770318282007501),
   (1874137613, 40564819207303557092694628160718),
   (1874195654, 37778931917134493650126)]

noncomputable def xs35 : List (ℕ × ℕ) :=
  [(1875211608, 2417851927459665113485772),
   (1876305183, 9903521200014989514041895625),
   (1876686279, 154743390358893081401774793),
   (1876699712, 633825356800959327249346252483),
   (1877408656, 2596148429268317704812846640144069),
   (1877720968, 43556142965880123379980347616092847644349),
   (1878100072, 9903576982969068660824626123),
   (1878659433, 590299189180232930238),
   (1879003432, 9903521199726759112323825868),
   (1879095791, 43556142965880123323311949823009476563149),
   (1880226897, 590584042109254373838),
   (1881264352, 680564733841876926926965459664344799431),
   (1882101887, 2596148429267414030439954433470144),
   (1882291709, 166153499473114484401206280710001613),
   (1882376926, 40564822834080804196786725146312),
   (1883563208, 9903520314283043320862350028),
   (1884288744, 590299258462134080971),
   (1885932472, 2787593149816327896318742247518172612660419),
   (1886323831, 590512054918322331851),
   (1887335232, 147492888343029196),
   (1887381769, 2418737371263164101126088),
   (1887505864, 166153499473115369556763477942475965),
   (1887927416, 885443716912459780047),
   (1888515457, 633825300999558505897093551302),
   (1889799553, 590516488149208945610),
   (1891816144, 154742504914139844759034060),
   (1893140175, 40564819263971738642330250386127),
   (1893831384, 9226822030069093318),
   (1894035527, 2787593149816327892691964787530513812491724),
   (1894335798, 633825356782806355060531122621),
   (1894755998, 2787593149816327892691965000255515237044924),
   (1895751887, 37779148107483013189839),
   (1895778005, 38664380083495690802379),
   (1895836388, 2787593149816327892692850227796583520529352),
   (1896325576, 2417865478790939647727050),
   (1896748399, 680564733841876983595147010399270101964),
   (1897291856, 680564733841876926940584272940776019150),
   (1898260392, 633825300114114772491491749323),
   (1898593511, 2787593149816327892691978619210870056790213),
   (1898821558, 216174706273817797),
   (1899877055, 158369282369588165033028040)]

noncomputable def xs36 : List (ℕ × ℕ) :=
  [(1900006733, 590295864815142315723),
   (1900111664, 2323543435307965),
   (1901340815, 166153499473171152799088685970795717),
   (1902225247, 2787593149816327892691964784151435954803148),
   (1902371807, 178405961588244985132342414578982458052908477),
   (1902849033, 9227965276752979402),
   (1903330828, 40564819207303340919663887701454),
   (1903518840, 154742504915176159768137680),
   (1903653631, 2418737083016540020809679),
   (1904817016, 154743390642619849210353357),
   (1905049175, 9903520314286490289610857680),
   (1905873200, 10633823966279383651628250918455268303),
   (1906740000, 10633823966279327868674261905991521732),
   (1907713305, 9903520314283096376459074255),
   (1907891672, 571715361485),
   (1908112575, 2787593149816327892691965072311443217634507),
   (1908408376, 166153499473114484116353608503780814),
   (1908441431, 633825356800959328898066287299),
   (1908817296, 43556142965880123379980347617994975743428),
   (1910018423, 9903520314286419925502530241),
   (1910896809, 633825300127954263778067206862),
   (1911361823, 680564733841876926926969891280388316867),
   (1911538359, 144169364804865232),
   (1913567369, 3377700056225233),
   (1913897545, 154742505126917090278888398),
   (1914008911, 154743408801133521136733894),
   (1914311744, 9903520314286507890458185421),
   (1915230911, 680564733841876926940872504669774223821),
   (1915620536, 2787593149816327892692850516114920808064455),
   (1916141279, 633825300114330873556714728139),
   (1916411479, 9903521218173503185829976264),
   (1917034106, 166153499473114502559719956251237574),
   (1917519273, 166153499473114484112976707510603217),
   (1918831534, 2787593149816327892692850227796583527748556),
   (1918844232, 2596148429267427937641666777016264),
   (1919323375, 43556142965880123323311949752126008447943),
   (1919434622, 680564733841876927830639675884806854583),
   (1919851799, 680564733841876927812481160799228955854),
   (1919937400, 40564822834080799693706183776452),
   (1920154815, 680564733841876926926752593689224420809),
   (1921088496, 2787593149816327892691978623730691102531272),
   (1921601342, 633825300999558488059618191053),
   (1922214415, 2596148429267413817644348056216015)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem covered : Complete 1000000000 922375001 := by
  refine splice 1000000000 25000000 897375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1000000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1025000000 25000000 872375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1025000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1050000000 25000000 847375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1050000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1075000000 25000000 822375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1075000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1100000000 25000000 797375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1100000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1125000000 25000000 772375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1125000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1150000000 25000000 747375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1150000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1175000000 25000000 722375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1175000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1200000000 25000000 697375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1200000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1225000000 25000000 672375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1225000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1250000000 25000000 647375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1250000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1275000000 25000000 622375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1275000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1300000000 25000000 597375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1300000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1325000000 25000000 572375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1325000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1350000000 25000000 547375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1350000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1375000000 25000000 522375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1375000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1400000000 25000000 497375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1400000000 25000000 xs16 (by decide +kernel) (by decide +kernel)
  refine splice 1425000000 25000000 472375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1425000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1450000000 25000000 447375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1450000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1475000000 25000000 422375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1475000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1500000000 25000000 397375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1500000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1525000000 25000000 372375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1525000000 25000000 xs21 (by decide +kernel) (by decide +kernel)
  refine splice 1550000000 25000000 347375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1550000000 25000000 xs22 (by decide +kernel) (by decide +kernel)
  refine splice 1575000000 25000000 322375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1575000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1600000000 25000000 297375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1600000000 25000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 1625000000 25000000 272375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1625000000 25000000 xs25 (by decide +kernel) (by decide +kernel)
  refine splice 1650000000 25000000 247375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1650000000 25000000 xs26 (by decide +kernel) (by decide +kernel)
  refine splice 1675000000 25000000 222375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1675000000 25000000 xs27 (by decide +kernel) (by decide +kernel)
  refine splice 1700000000 25000000 197375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1700000000 25000000 xs28 (by decide +kernel) (by decide +kernel)
  refine splice 1725000000 25000000 172375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1725000000 25000000 xs29 (by decide +kernel) (by decide +kernel)
  refine splice 1750000000 25000000 147375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1750000000 25000000 xs30 (by decide +kernel) (by decide +kernel)
  refine splice 1775000000 25000000 122375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1775000000 25000000 xs31 (by decide +kernel) (by decide +kernel)
  refine splice 1800000000 25000000 97375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1800000000 25000000 xs32 (by decide +kernel) (by decide +kernel)
  refine splice 1825000000 25000000 72375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1825000000 25000000 xs33 (by decide +kernel) (by decide +kernel)
  refine splice 1850000000 25000000 47375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1850000000 25000000 xs34 (by decide +kernel) (by decide +kernel)
  refine splice 1875000000 25000000 22375001 ?_ ?_
  · exact certify markE5B63.ok pick 25000000 1875000000 25000000 xs35 (by decide +kernel) (by decide +kernel)
  exact certify markE5B63.ok pick 25000000 1900000000 22375001 xs36 (by decide +kernel) (by decide +kernel)

end CubeWindows

theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  change ∀ n : ℕ, 1000000000 ≤ n → n ≤ 1922375000 → CubeWindows.out.testBit n = true
  intro n hl hu
  exact CubeWindows.covered n hl (by omega)

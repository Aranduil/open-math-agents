import OMAReductions.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @Cube-Oakley
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/402132
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/354830
-- The recurrence and the prior C++ check are due to @PythonProgrammer77.
-- Use certified integer checkpoints following @bjquinn.
-- The preliminary rows are shared with my upper-interval certificate.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405552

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

def out : ℕ := table 26 177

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


theorem addFour {s b v : ℕ} (hs : Covers 5 63 s)
    (hb : b = 0 ∨ 64 ≤ b) (hu : b ≤ 177)
    (hv : s.testBit v = true) (hl : v < 1000000000)
    (hn : b^4+v < 1000000000) : out.testBit (b^4+v) = true := by
  rcases hb with rfl | hb
  · rw [show (0 : ℕ)^4 + v = v by simp]
    exact keep 25 177 v (hs v hv hl _ (by decide +kernel))
  · rw [Nat.add_comm] at hn ⊢
    exact takeTerm (k := 25) (b := b) (t := 177) (m := v)
      (by omega) hu (hs v hv hl _ (by omega)) hn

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


-- A zero low byte permits omission of the fourth power as well.
def extraOK (n d : ℕ) : Bool :=
  let b := d % 256
  decide (n < 1000000000) &&
    (if b = 0 then checkDigits 25 177 n (d / 256) else
      decide (2 ≤ b ∧ b ≤ 177 ∧ b^4 ≤ n) &&
        checkDigits 25 (b-1) (n-b^4) (d / 256))

theorem extraBit (n d : ℕ) (h : extraOK n d = true) : out.testBit n = true := by
  simp only [extraOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨hn,h⟩ := h
  split at h
  · exact keep 25 177 n (digitsOK 25 177 _ _ hn h)
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  have a := digitsOK 25 _ _ _ (lt_of_le_of_lt (Nat.sub_le _ _) hn) h.2
  have hh := takeTerm (k := 25) (b := d%256) (t := 177) (m := n-(d%256)^4)
    h.1.1 h.1.2.1 a (show n-(d%256)^4+(d%256)^4 < 1000000000 by
      rwa [Nat.sub_add_cancel h.1.2.2])
  change (table 26 177).testBit (n-(d%256)^4+(d%256)^4) = true at hh
  rwa [Nat.sub_add_cancel h.1.2.2] at hh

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
    (hb : b = 0 ∨ 64 ≤ b) (hu : b ≤ 177) (hlt : lo+n < 1000000000)
    (h : (slide p b lo).testBit n = true) : out.testBit (lo+n) = true := by
  simp only [slide] at h
  split at h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨hl, ht⟩ := p.ok _ h
    have hh := addFour hs hb hu ht hl (by omega)
    rwa [show b^4+(p.off+(lo-(b^4+p.off)+n)) = lo+n by omega] at hh
  · rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl, ht⟩ := p.ok _ h.2
    have hh := addFour hs hb hu ht hl (by omega)
    rwa [show b^4+(p.off+(n-(b^4+p.off-lo))) = lo+n by omega] at hh

def draw {s : ℕ} (f : ℕ → Piece s) (stride lo width i : ℕ) : ℕ :=
  let b := if i = 0 then 0 else i+63
  let w := b^4
  if lo < w+1000000000 ∧ w < lo+width then
    slide (f ((lo-w)/stride)) b lo
  else 0

def block {s : ℕ} (f : ℕ → Piece s) (stride lo width : ℕ) (xs : List (ℕ × ℕ)) : ℕ :=
  (List.range 115).foldl (fun v i => v ||| draw f stride lo width i) (fill lo xs)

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
  ∀ n, lo ≤ n → n < lo+width → n < 1000000000 → out.testBit n = true

theorem certify {s : ℕ} (hs : Covers 5 63 s) (f : ℕ → Piece s) (stride lo width : ℕ)
    (xs : List (ℕ × ℕ))
    (extra : xs.all (fun p => decide (lo ≤ p.1) && extraOK p.1 p.2) = true)
    (eq : block f stride lo width xs % (1 <<< width) = (1 <<< width)-1) :
    Complete lo width := by
  intro n hl hu hlt
  have ht := congrArg (fun x => x.testBit (n-lo)) eq
  simp only [Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show n-lo < width by omega),Bool.true_and] at ht
  rw [← Nat.add_sub_of_le hl]
  rcases unionHits (List.range 115) (draw f stride lo width) (fill lo xs) _ ht with h|⟨i,hi,h⟩
  · exact filled lo _ xs extra h
  rw [List.mem_range] at hi
  simp only [draw] at h
  generalize hb : (if i = 0 then 0 else i + 63) = b at h
  have bounds : (b = 0 ∨ 64 ≤ b) ∧ b ≤ 177 := by split at hb <;> omega
  split at h
  · have hn : lo+(n-lo) < 1000000000 := by omega
    exact slide_bit hs _ bounds.1 bounds.2 hn h
  · simp at h

theorem splice (lo a b : ℕ) (left : Complete lo a) (right : Complete (lo+a) b) :
    Complete lo (a+b) := by
  intro n hl hu hlt
  by_cases h : n < lo+a
  · exact left n hl h hlt
  exact right n (by omega) (by omega) hlt


noncomputable def seed := markE5B63.v

-- Consecutive seed windows overlap by 15 million positions. After the
-- optional fourth-power shift a single one suffices for any one output window.
noncomputable def part0 : Piece seed :=
  piece seed 0 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part1 : Piece seed :=
  piece seed 15000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part2 : Piece seed :=
  piece seed 30000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part3 : Piece seed :=
  piece seed 45000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part4 : Piece seed :=
  piece seed 60000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part5 : Piece seed :=
  piece seed 75000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part6 : Piece seed :=
  piece seed 90000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part7 : Piece seed :=
  piece seed 105000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part8 : Piece seed :=
  piece seed 120000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part9 : Piece seed :=
  piece seed 135000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part10 : Piece seed :=
  piece seed 150000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part11 : Piece seed :=
  piece seed 165000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part12 : Piece seed :=
  piece seed 180000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part13 : Piece seed :=
  piece seed 195000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part14 : Piece seed :=
  piece seed 210000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part15 : Piece seed :=
  piece seed 225000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part16 : Piece seed :=
  piece seed 240000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part17 : Piece seed :=
  piece seed 255000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part18 : Piece seed :=
  piece seed 270000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part19 : Piece seed :=
  piece seed 285000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part20 : Piece seed :=
  piece seed 300000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part21 : Piece seed :=
  piece seed 315000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part22 : Piece seed :=
  piece seed 330000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part23 : Piece seed :=
  piece seed 345000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part24 : Piece seed :=
  piece seed 360000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part25 : Piece seed :=
  piece seed 375000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part26 : Piece seed :=
  piece seed 390000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part27 : Piece seed :=
  piece seed 405000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part28 : Piece seed :=
  piece seed 420000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part29 : Piece seed :=
  piece seed 435000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part30 : Piece seed :=
  piece seed 450000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part31 : Piece seed :=
  piece seed 465000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part32 : Piece seed :=
  piece seed 480000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part33 : Piece seed :=
  piece seed 495000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part34 : Piece seed :=
  piece seed 510000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part35 : Piece seed :=
  piece seed 525000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part36 : Piece seed :=
  piece seed 540000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part37 : Piece seed :=
  piece seed 555000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part38 : Piece seed :=
  piece seed 570000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part39 : Piece seed :=
  piece seed 585000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part40 : Piece seed :=
  piece seed 600000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part41 : Piece seed :=
  piece seed 615000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part42 : Piece seed :=
  piece seed 630000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part43 : Piece seed :=
  piece seed 645000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part44 : Piece seed :=
  piece seed 660000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part45 : Piece seed :=
  piece seed 675000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part46 : Piece seed :=
  piece seed 690000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part47 : Piece seed :=
  piece seed 705000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part48 : Piece seed :=
  piece seed 720000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part49 : Piece seed :=
  piece seed 735000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part50 : Piece seed :=
  piece seed 750000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part51 : Piece seed :=
  piece seed 765000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part52 : Piece seed :=
  piece seed 780000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part53 : Piece seed :=
  piece seed 795000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part54 : Piece seed :=
  piece seed 810000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part55 : Piece seed :=
  piece seed 825000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part56 : Piece seed :=
  piece seed 840000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part57 : Piece seed :=
  piece seed 855000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part58 : Piece seed :=
  piece seed 870000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part59 : Piece seed :=
  piece seed 885000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part60 : Piece seed :=
  piece seed 900000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part61 : Piece seed :=
  piece seed 915000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part62 : Piece seed :=
  piece seed 930000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part63 : Piece seed :=
  piece seed 945000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part64 : Piece seed :=
  piece seed 960000000 30000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part65 : Piece seed :=
  piece seed 975000000 25000000 (by decide +kernel) (by
    dsimp only [seed, markE5B63, cache, save, id, Nat.reduceShiftRight,
      Nat.reduceShiftLeft, Nat.reduceMod]
    exact save _)
noncomputable def part66 : Piece seed :=
  piece seed 990000000 10000000 (by decide +kernel) (by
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
  | 39 => part39
  | 40 => part40
  | 41 => part41
  | 42 => part42
  | 43 => part43
  | 44 => part44
  | 45 => part45
  | 46 => part46
  | 47 => part47
  | 48 => part48
  | 49 => part49
  | 50 => part50
  | 51 => part51
  | 52 => part52
  | 53 => part53
  | 54 => part54
  | 55 => part55
  | 56 => part56
  | 57 => part57
  | 58 => part58
  | 59 => part59
  | 60 => part60
  | 61 => part61
  | 62 => part62
  | 63 => part63
  | 64 => part64
  | 65 => part65
  | _ => part66

-- Explicit representations for the remaining positions, grouped by window.
-- The second component gives the fourth-power base in its low byte, or zero for omission, then
-- bases for exponents 5 through 29 in six-bit digits, least exponent first.
noncomputable def xs0 : List (ℕ × ℕ) :=
  [(250122398, 10633823966279327868674173120155098661),
   (250168734, 40564819207303557022076789709603),
   (250177813, 2251825599536420),
   (250317374, 10633823966282953760689301469949776148),
   (250318825, 9903521199731350977688822050),
   (250486496, 2418737083016574518121503),
   (250539313, 40564819208188784651424239948051),
   (250668470, 43556142965880126950089408595175330338082),
   (250704931, 633825300999558416312194930432),
   (250729347, 154799173308467000854451478),
   (250740894, 2787593149816327892692850227797709132374306),
   (250764543, 166153499473115369844923205504129308),
   (250799750, 2787593149816327892692850227866978244367125),
   (250821118, 680564733841880553704208130494808923167),
   (250836293, 633825300999562921535922757925),
   (250846661, 38664375579895379926561),
   (250867705, 680564733841876926927037533200632288539),
   (250919447, 166153499473114484401206259371724822),
   (250922272, 43556142965880123379980347633663618618404),
   (250927623, 2787593149816327892691965000341814013891350),
   (250989432, 166153499473114484116441578160213785),
   (251017479, 166153499476741261576324744489539875),
   (251046535, 166153499476741261571819770730500381),
   (251094345, 166153499476741261571821174527102484),
   (251158542, 37792766993031140479510),
   (251186957, 10633823966279327868674172037831688220),
   (251308520, 9903520314499214981925788444),
   (251346168, 166153499473114498236352274914072087),
   (251350927, 166153499476741261576323396005057562),
   (251377133, 166153499476741261576323400355533337),
   (251390039, 43556142965880123323312170515635389861908),
   (251414131, 43556142965880123323325784881370238263078),
   (251472058, 166153499476741261571909380265397275),
   (251516007, 37792767008999827872797),
   (251613605, 680564733841880553704212562351166390295),
   (251618886, 43556142965880126950089408665544620790560),
   (251621088, 166153499473115369556692829355678493),
   (251628512, 38664663896862971076642),
   (251636964, 166153499473171152799088681745093663),
   (251698655, 2596148432894191273198745893902110),
   (251790767, 5629499944359195),
   (251935576, 40564819208189072881796084109089),
   (252063598, 633825300114118168058821612056),
   (252081121, 9903521200014989488341489951),
   (252084196, 9903520328406418621622003456),
   (252093767, 2787593149816327892691978619227091465624613),
   (252148649, 633825300114330945549159915814),
   (252165422, 38664663808905743433748),
   (252201336, 604130869819127126300),
   (252270035, 166153499473114497952539221081462303),
   (252327688, 2252650834156319),
   (252418806, 154799173596785337855809566),
   (252427095, 40564819208188784633823518512384),
   (252427096, 40564819208188784633823518512384),
   (252487764, 9229001536858902812),
   (252489465, 2787593149816327892691964784135226816413724),
   (252563192, 40564819207303345351528503612182),
   (252602904, 166153499476741261571821175128986139),
   (252626048, 40564819263971738731970507888681),
   (252639213, 43556142965880123323325784810696416287011),
   (252665364, 2787593149816327892691964787546705852634657),
   (252711126, 37792771424642687898906),
   (252744832, 633825356782512496864043995420),
   (252747543, 2596148429267413814353239831009576),
   (252748333, 2417865762519339733356054),
   (252803765, 2417851855402066971480604),
   (252987759, 2787593149816327892692850232301832149130012),
   (253012704, 36026924176662),
   (253072551, 37792771514222269274142),
   (253127240, 590299189459136342060),
   (253135344, 43556142965880123324197393538578138767140),
   (253210760, 9903520314283042212828680960),
   (253230447, 633825356782517000184564847381),
   (253288070, 2418737082945926655727909),
   (253314425, 10633823966279326997065586585611114524),
   (253327232, 144169090598410273),
   (253384486, 154742505132474816480300824),
   (253416176, 633828926891573546315219472675),
   (253515215, 166153499473114484118605382069373725),
   (253566552, 590300315638348906514),
   (253763312, 2418737371175194718346792),
   (253846201, 2787593149816327892691978907370851493203991),
   (253961007, 633828926891573546315216542500),
   (253981766, 2474520325342061853151005),
   (253990176, 9907147091746391061350846749),
   (254016095, 10633823966279383651628321317412182053),
   (254018192, 2474520037111689382220826),
   (254049472, 158369282657748202501968660),
   (254085495, 680564733841876983595147009317141797151),
   (254125348, 590299189459071326246),
   (254167811, 9226837728187194656),
   (254170641, 680564733841876926940584344688340058134),
   (254188247, 9903520314571362216155549202),
   (254216446, 2417865762607300464350241),
   (254258520, 2787593149816327892691978619140475476792064),
   (254288591, 2418737082946201545152032),
   (254324240, 154742518751360089188207381),
   (254417790, 2596148432894191273109152868950051),
   (254501888, 633825300999558504248025305635),
   (254507160, 2787593149816327892748633186467067258210595),
   (254537186, 166153499473171152799002374309106212),
   (254755032, 2417851643734537980337698),
   (254840376, 158369282369586812589233179),
   (254840702, 604419188430949519654),
   (254849530, 680564733841880553704212650337867338272),
   (254880471, 9444050102234912281),
   (254883544, 43556142965880126950089408595154469655338),
   (254946015, 2787593149816327892691965072399382681373718),
   (254993613, 10633823966279326983230457341853057055),
   (255125861, 154799173308538988799480856),
   (255155374, 158369282369586817071797795),
   (255184063, 40564819207303344226995067491870),
   (255247670, 590299277699359904276),
   (255375016, 590584130375128486656),
   (255496783, 2787593149816327892691964784081869836899608),
   (255543809, 2787593149816327892691964787460119714896413),
   (255546390, 680564733841876926926749216513287608094),
   (255548534, 2787593149816327892691978619140501109293081),
   (255548535, 2787593149816327892691978619140501109293081),
   (255619229, 680564733841880553704212562372175631141),
   (255626092, 9903521199731261363201528342),
   (255630784, 5629525304134943),
   (255661768, 40564822834080799691782709514523),
   (255665304, 10633823966279326997065586280668470572),
   (256057096, 40564819207303345352869072377372),
   (256067352, 2787593149816327892692850232300204832592919),
   (256187648, 9223443815019517215),
   (256193876, 40564819207303557020694547010068),
   (256210151, 9226837728188963870),
   (256237487, 154742504910673389745919516),
   (256267534, 37779148037140039204892),
   (256296040, 2787593149816327892691965000253844896423971),
   (256320208, 2787593149816327892748633470107231472241934),
   (256452912, 149744688088404757),
   (256464536, 680564733841876926927037534850368356369),
   (256465735, 2418737083016845167165469),
   (256732368, 43556142965880123323311949804065048024347),
   (256865209, 43556142965880123323325784879724729963520),
   (256916768, 43556142965880126950089408683115198545940),
   (256943191, 2596148429324082216652924400962067),
   (257178664, 633825300114114788735536414743),
   (257196779, 144115218878829312),
   (257303180, 2787593149816327892691964784151435421210397),
   (257354551, 2787593149816327892748633186380481199068953),
   (257537039, 680564733841876926926752680524605559317),
   (257583583, 590516576381259977472),
   (257595531, 633825300114114701590176088102),
   (257606389, 154742505126915711610147862),
   (257725741, 2787593149816327892691964784170655855906580),
   (257729448, 43556142965880123323311954256266131756568),
   (257741424, 2474520041616904533807637),
   (257783000, 680564733841876926926749268761700734749),
   (257783733, 680564733841876927812193002144744620063),
   (257867495, 590299189184325543722),
   (258138638, 2787593149816327892692850227868601271161107),
   (258146179, 680564733841880553704208059880649774873),
   (258266903, 2787593149816327892691964784153093275357210),
   (258354048, 633825300114336503055769570072),
   (258421384, 680564733841876983595151514299749586202),
   (258460259, 680564733841876983595151600890517068060),
   (258491069, 166153499473114484112977003931910170),
   (258604958, 40564819208188784564554100430105),
   (258675913, 2787593149816327892691978623644349365524506),
   (258682959, 2787593149816327892691978619140750352519965),
   (258922616, 590511983175861802009),
   (259013680, 680564733841876983595435327666437443360),
   (259049399, 154799173596785333507429141),
   (259056297, 2787593149816327892692850227886193451862287),
   (259105536, 633825300114114772526516344602),
   (259184760, 2596148429267413814354858847000860),
   (259211378, 2418737083016570291377176),
   (259231928, 40564819207317180499190291321368),
   (259282311, 43556142965880126950089408596528714792986),
   (259344533, 166153499473114484334778164191597078),
   (259394759, 13835059430357767458),
   (259472197, 9907147091741887491786166812),
   (259479773, 40564819208188784564832736433190),
   (259497737, 10633823966279326983230456508751009562),
   (259533587, 154742504914051918324798487),
   (259579113, 9903520314286419929716690704),
   (259752616, 680564733841876926926752593684929435165),
   (259794437, 166153499473115369556763164465664020),
   (259865210, 154742518745802637735926044),
   (259878159, 166153499476741261576324770450151453),
   (260049793, 40564819207303340919664092140823),
   (260265151, 154742504910762178930479398),
   (260394640, 166153499473114484329148695398326821),
   (260482429, 154743390360017571961523988),
   (260676049, 166153499473114484116441578149747743),
   (260733408, 2787593149816327892691978619209495655683353),
   (260757374, 40564819207303345353174133544732),
   (260837530, 40564819207303340937505181899040),
   (260860350, 43556142965880123323311949804060553845791),
   (260944272, 36043380495641),
   (260953950, 2787593149816327892691964784133848133047321),
   (260998117, 40564822834080799763525778248448),
   (261058952, 2418737371264782770143256),
   (261078487, 40564819207303557092729602380544),
   (261150664, 680564733841880553704496290527850794013),
   (261256077, 2417865478878904871852318),
   (261301272, 40564819207317181535449729144093),
   (261559664, 37778931863811874216219),
   (261563832, 154799173596785337855810589),
   (261603158, 2474520325255479002566931),
   (261630552, 40564819207303346477419814129690),
   (261818585, 633825300127954263804158678303),
   (261901111, 2787593149816327892691965072311451404966430),
   (261929639, 148706749252419614),
   (262099572, 166153499476741261576325018966802450),
   (262136336, 9903520314286421578863583779),
   (262252073, 9903520314286491672796010268),
   (262293167, 166153499473114484401294245395536411),
   (262403221, 166153499476741261576324774755503905),
   (262408408, 56668397794435756578844),
   (262436024, 680564733841876926940872504974314345237),
   (262655624, 2417851642696602627578145),
   (262678814, 40564819263972026962346659416346),
   (262684535, 144115210170702367),
   (262783607, 633825300128237990829724245282),
   (262839536, 40564819263971738643739008275478),
   (262890335, 40564822834081087923558941724950),
   (263119152, 40564822834080799691799556054303),
   (263129218, 9444138063153483284),
   (263156853, 43556142965880123379980347546828037953050),
   (263301841, 158369282657834784745803809),
   (263336574, 590299258457854842134),
   (263422430, 43556142965880126950089408683115198731550),
   (263424200, 9903520314499286725060467495),
   (263508863, 40564819207303557110321184444200),
   (263511050, 166153499473114498236352301153636381),
   (263682111, 2474520325342061775863833),
   (263691023, 2417865762605685073418017),
   (263946456, 166153499473114484116425600952194071),
   (263960968, 2596148432894191277702345521255424),
   (264024624, 43556142965880123324197393467904386667806),
   (264080765, 2787593149816327892691965000325596876836381),
   (264213231, 43556142965880126950089408596554618508325),
   (264232359, 37778935330297816011293),
   (264244528, 680564733841876926940872503329340757788),
   (264314441, 9903520328118172028226502679),
   (264331264, 40564822834080804195411732698651),
   (264357215, 633825300114114753525660766483),
   (264490529, 9903520314503806568305550374),
   (264690103, 144186931960352020),
   (264763599, 10633823966279326997065584941299930397),
   (264853496, 680564733841876926940588866159323074084)]

noncomputable def xs1 : List (ℕ × ℕ) :=
  [(265001551, 2787593149816327892692850227796600843195676),
   (265002196, 604130940466973824546),
   (265056033, 604130870097628631832),
   (265103267, 9907147092030116489120193317),
   (265121175, 590517612640823581213),
   (265313177, 633828926891578137845700908838),
   (265538136, 2596148429267413814319159276949024),
   (265634840, 38664663810272012901922),
   (265715558, 604419098825113948439),
   (265945675, 43556142965880123323311949752091316343331),
   (265976936, 148706775088255775),
   (266068735, 154799173308468650051951906),
   (266200751, 9439616837462907163),
   (266464068, 154799173312971970575651866),
   (266485682, 680564733841876926940588776540339475225),
   (266524703, 9226820136122651904),
   (266698712, 2305706497007908),
   (266809639, 37779153665265057857553),
   (266841630, 2787593149816327896318742242924932989356820),
   (266893209, 9903520328118172032586448913),
   (267025635, 38664380082125596302882),
   (267048167, 633825300128238077141267518506),
   (267168199, 2596148429267414036067530282614801),
   (267173928, 166153499476741261576323400367035904),
   (267195628, 9223372063375577621),
   (267222368, 2787593149816327892691978619139101141783808),
   (267426369, 37778931934975659087906),
   (267709228, 2596148429268299262573996730945041),
   (267727240, 154799173308468375244226580),
   (267748079, 9903521199731261371855409964),
   (267804592, 40564819207303561525677089100585),
   (267934286, 43556142965880123323325784897313223005976),
   (268195759, 2787593149816327892691964784135226212548629),
   (268234869, 166153499473171152799090334691756042),
   (268338054, 9903520314504844481252299026),
   (268515359, 40564819207303345352899268222752),
   (268621285, 633825300114118080097349409055),
   (268854031, 40564819207303345353143881130020),
   (268932112, 633828926891861862973438088481),
   (268980912, 2253209180836379),
   (269064943, 2596148429324082500379670860697372),
   (269079985, 178405961588244985132285746181239685785930509),
   (269232048, 2596148429267413814318046213643820),
   (269413134, 604136497913528587039),
   (269498309, 43556142965880123323312170429298022485277),
   (269621727, 680564733841880553704212563725692195840),
   (269693128, 10633823966279326997065584941300143390),
   (269696176, 2323817841328148),
   (269715726, 154742505131350600345374996),
   (269904761, 43556142965880126950089408596274854527006),
   (269913015, 2417865478880557816548897),
   (270101384, 2787593149816327892748633181875503022456860),
   (270433248, 680564733841876983595151600890505632032),
   (270481311, 178405961588244985132285746184564608954682135),
   (270531260, 10633823966282953760689300370182455330),
   (270605795, 43556142965880123323312165996100816404494),
   (270631544, 633825300114118078469563046173),
   (270825808, 9903521200014988114019064352),
   (270960129, 680564733841876926940584344971201729305),
   (271022809, 9903520328118188250379867672),
   (271061189, 9226749754506205213),
   (271391351, 9907147091741887208120195355),
   (271394559, 680564733841876983595147079690181989916),
   (271409327, 166153499473114484116443192464088865),
   (271418105, 9511604092955541530),
   (271462816, 680564733841876927812193000796124910872),
   (271517847, 2787593149816327892691964788672631528447020),
   (271780271, 37792767009008338114329),
   (271852294, 40564819207303344226715829589281),
   (271866033, 680564733841876927812193000796793903648),
   (271986453, 10633823966279326997071144037065642003),
   (272060455, 40564819207303340919912999965978),
   (272098024, 158369282374107982456985374),
   (272249824, 154742504910726445474775063),
   (272325321, 154742504916302034377904917),
   (272347040, 154799173308556580973959193),
   (272569530, 633825300999562921565987559460),
   (272827143, 154742523357416629949549587),
   (272910478, 166153499473115369561196670107271192),
   (273458976, 590295811183691699482),
   (273709847, 154743390358893047176237312),
   (273972912, 154742518750323833838964248),
   (273982232, 154743390358979659299118113),
   (274052489, 10633823966279326983230458161575352346),
   (274076100, 178405961588244985132285746181186904941334016),
   (274078317, 40564819207303557091076163704859),
   (274226305, 178405961588244985132285746397359695643808000),
   (274236782, 590511984266720886811),
   (274740235, 166153499473114497953663437831671836),
   (274877573, 2417851855473814347698460),
   (275119088, 178405961588244985132285746181187716955459862),
   (275230533, 680564733841880553704496289127816400920),
   (275285838, 166153499476741261571820896023222045),
   (275514552, 2596148429268299257980808114594091),
   (275533155, 680564733841876927812197434036197774102),
   (275579583, 9903520328406418622171633461),
   (275622830, 2787593149816327892691965072312795742360358),
   (276171024, 9227875662868897061),
   (276532397, 178405961588244985132285746397359674439504150),
   (276765804, 2474520037094089344368659),
   (276813000, 2787593149816327892692850227797984022879263),
   (276821539, 9903576982969067033245030687),
   (276954656, 154743390358891694143052320),
   (277146952, 2596148429267427649411264991845408),
   (277339199, 2787593149816327896318742242995323343637760),
   (277355656, 680564733841876983595147010399142171926),
   (277513862, 680564733841880553704208146738375037721),
   (277556030, 680564733841876926926969892620405313562),
   (277844271, 40564819207303340901771259155233),
   (277849638, 633825356782800815170926138647),
   (277937119, 40564819207303561524307046699799),
   (278072392, 9445174344284115234),
   (278097419, 40564819207317181535449866308623),
   (278313639, 633825300128238077171398316825),
   (278424761, 633825300999846648346189122840),
   (278593381, 10633823966279326983230509259539398678),
   (278729051, 166153499473114484329236626317463061),
   (278775904, 680564733841876926940872592935244468244),
   (278850936, 166153499476741261571891818148138258),
   (278920089, 43556142965880126950089408596275257170974),
   (278951088, 633825300999562921286749674270),
   (279262229, 9511692053883606299),
   (279441390, 43556142965880123324197393466830778308119),
   (279451119, 38664381208020533858324),
   (279545282, 166153499473171152510842336773970976),
   (279775838, 154742504914139874896910109),
   (279779975, 680564733841876983595435327636844581147),
   (279789422, 37779153665239357280290),
   (279825213, 166153499473115369561196704452219156),
   (279912727, 10633823966279326983230509276326156835)]

noncomputable def xs2 : List (ℕ × ℕ) :=
  [(280032975, 154742505198990897698840099),
   (280098358, 37778931950944599938840),
   (280179174, 590295864819507744795),
   (280213381, 2417865474359091807879186),
   (280665752, 40564819207303344227278466848025),
   (280782560, 166153499473114484113065493202851874),
   (281044985, 633825300114402932803850212899),
   (281184446, 680564733841876926926749302824481675041),
   (281218328, 40564819207303340847912434274584),
   (281386492, 590299258462213984536),
   (282366419, 9903521199731350981445685787),
   (282668160, 166153499473114502559719956654771998),
   (283034975, 2417851855490027778071838),
   (283117086, 40564822834081087922158524766492),
   (283567192, 2787593149816327892691978907457463322303518),
   (283705304, 178405961588244985132285746397359674503713045),
   (283921983, 2787593149816327892692850516026985772471323),
   (284032245, 178405961588244985132285760016244964855909120),
   (284033646, 633825300114336503030546962717),
   (284126907, 10633823966279326983230509281014240284),
   (284165622, 9907147092030116489253371923),
   (284392594, 178405961588244985132285746181186918287411723),
   (284569055, 43556142965880126950089408596279682933546),
   (285114564, 2787593149816327896318742247428554217360159),
   (285480334, 40564819207303345351524933145879),
   (285583815, 2417870085973354012120608),
   (285758415, 38664663810280735823383),
   (286196396, 178405961588244985132285746181186905411098394),
   (286437800, 2787593149816327892692850232388170123809300),
   (286474440, 178405961588244985132285746397360795158773786),
   (286493576, 2474520041528698858623513),
   (286671415, 9903521199731349328558560028),
   (286889919, 43556142965880123323312170429056821811484),
   (286987719, 9511692053883650073),
   (287340564, 9903576982685341914577981470),
   (287386503, 2596148429324082212147670622935324),
   (287647287, 43556142965880123323312170429331709021721),
   (287722161, 35185059168273),
   (287729705, 633825300114330875214708364315),
   (287767096, 633825356782800726961021081626),
   (287869455, 680564733841876926940584274323288904984),
   (288046479, 2787593149816327896318742242926058473193485),
   (288227720, 680564733841880553704496377088150048789),
   (288756086, 680564733841876927812192931806732162846),
   (289181480, 633828926891861862999275032348),
   (289956343, 178405961588244985132285746401863295263952157),
   (290522879, 166153499473115369562320920539042588),
   (291139037, 166153499473114497948105956314616597),
   (291336592, 2305676437099806),
   (291407626, 633825300999846648071324701207),
   (292255647, 633825300114403019085981270042),
   (292436005, 2596148429267413817642948636203555),
   (292466112, 633825300114403019111887296023),
   (294555808, 2474520041616903926814493),
   (294738793, 40564819208189072883419581518336),
   (294842966, 9903576982685428221813807387)]

noncomputable def xs3 : List (ℕ × ℕ) :=
  [(295353918, 37792771514252885234176),
   (296037637, 2596148429324082212149328474017043),
   (296225918, 633825356782517088424600540953),
   (296391572, 2417851861031566247664929),
   (296723246, 178405961588244985132285746401864648178534927),
   (296976330, 10633823966282953760689370760669794579),
   (298064424, 604130956374924738560),
   (299174172, 2596148429267427937641641212679448),
   (299991512, 2417865478878900697371156),
   (300564063, 680564733841880553704208146738240099608),
   (301194771, 178405961588244985132285746185691866475974163),
   (302117111, 2417851855490036371013652),
   (303022296, 158369282657834789570232332),
   (303247936, 10633823966279326997065515637788382232),
   (303287405, 10633823966279326997065515912665487644),
   (303951128, 2787593149816327896318742242995327707647515),
   (305066351, 2417851639230941990535194),
   (305708864, 43556142965880126950089408684764052851216),
   (307401216, 9907147092030204424348718359),
   (307653352, 604135460009576431629),
   (308631071, 10633823966279326983446701557254621976),
   (309103238, 590299189982583264281)]

noncomputable def xs4 : List (ℕ × ℕ) :=
  [(311203016, 680564733841876927812197435376295828254),
   (311985760, 680564733841876983595147097290957870617),
   (313893406, 178405961588244985132285746181239686334453276),
   (314297742, 10633823966279326983230511182954876952),
   (314656960, 2417870085973362133176085),
   (315359591, 590517614290099392021),
   (316581336, 43556142965880123323311949823044495609119),
   (317353154, 2787593149816327896318742242924950295205151),
   (319079520, 166153499476741261576325049634263296),
   (319301384, 633825300114114753555726336028),
   (320698795, 2417851642608638017002527),
   (322732676, 178405961588244985132285746181258661432661279),
   (322839112, 154742518750235872913788692)]

noncomputable def xs5 : List (ℕ × ℕ) :=
  [(329633727, 43556142965880126950089408595175947640354),
   (337349480, 178405961588244985132286631624972820862489899),
   (338609216, 43556142965880123323311953129001095008020)]

noncomputable def xs6 : List (ℕ × ℕ) :=
  [(346664230, 37779148107508196103704)]

noncomputable def xs7 : List (ℕ × ℕ) :=
  [(366668538, 10633823966282953760689301491437345821)]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem covered : Complete 250000000 750000000 := by
  refine splice 250000000 15000000 735000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 250000000 15000000 xs0 (by decide +kernel) (by decide +kernel)
  refine splice 265000000 15000000 720000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 265000000 15000000 xs1 (by decide +kernel) (by decide +kernel)
  refine splice 280000000 15000000 705000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 280000000 15000000 xs2 (by decide +kernel) (by decide +kernel)
  refine splice 295000000 15000000 690000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 295000000 15000000 xs3 (by decide +kernel) (by decide +kernel)
  refine splice 310000000 15000000 675000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 310000000 15000000 xs4 (by decide +kernel) (by decide +kernel)
  refine splice 325000000 15000000 660000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 325000000 15000000 xs5 (by decide +kernel) (by decide +kernel)
  refine splice 340000000 15000000 645000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 340000000 15000000 xs6 (by decide +kernel) (by decide +kernel)
  refine splice 355000000 15000000 630000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 355000000 15000000 xs7 (by decide +kernel) (by decide +kernel)
  refine splice 370000000 15000000 615000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 370000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 385000000 15000000 600000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 385000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 400000000 15000000 585000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 400000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 415000000 15000000 570000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 415000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 430000000 15000000 555000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 430000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 445000000 15000000 540000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 445000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 460000000 15000000 525000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 460000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 475000000 15000000 510000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 475000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 490000000 15000000 495000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 490000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 505000000 15000000 480000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 505000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 520000000 15000000 465000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 520000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 535000000 15000000 450000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 535000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 550000000 15000000 435000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 550000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 565000000 15000000 420000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 565000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 580000000 15000000 405000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 580000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 595000000 15000000 390000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 595000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 610000000 15000000 375000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 610000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 625000000 15000000 360000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 625000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 640000000 15000000 345000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 640000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 655000000 15000000 330000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 655000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 670000000 15000000 315000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 670000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 685000000 15000000 300000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 685000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 700000000 15000000 285000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 700000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 715000000 15000000 270000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 715000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 730000000 15000000 255000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 730000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 745000000 15000000 240000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 745000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 760000000 15000000 225000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 760000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 775000000 15000000 210000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 775000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 790000000 15000000 195000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 790000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 805000000 15000000 180000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 805000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 820000000 15000000 165000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 820000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 835000000 15000000 150000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 835000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 850000000 15000000 135000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 850000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 865000000 15000000 120000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 865000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 880000000 15000000 105000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 880000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 895000000 15000000 90000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 895000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 910000000 15000000 75000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 910000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 925000000 15000000 60000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 925000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 940000000 15000000 45000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 940000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 955000000 15000000 30000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 955000000 15000000 [] (by decide +kernel) (by decide +kernel)
  refine splice 970000000 15000000 15000000 ?_ ?_
  · exact certify markE5B63.ok pick 15000000 970000000 15000000 [] (by decide +kernel) (by decide +kernel)
  exact certify markE5B63.ok pick 15000000 985000000 15000000 [] (by decide +kernel) (by decide +kernel)

end CubeWindows

theorem OMA.solution : OMA.R_oeis_a393029_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  change ∀ n : ℕ, 250000000 ≤ n → n < 1000000000 → CubeWindows.out.testBit n = true
  intro n hl hu
  exact CubeWindows.covered n hl hu hu

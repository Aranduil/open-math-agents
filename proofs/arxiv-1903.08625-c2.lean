import OMAStatements.S_arxiv_1903_08625_c2
import Mathlib

namespace OMA.P_arxiv_1903_08625_c2

open OMA.S_arxiv_1903_08625_c2 Filter Topology

/-! ## Integers and rational codes as primitive recursive data -/

lemma encode_int_sum (z : ℤ) :
    Encodable.encode (Equiv.intEquivNatSumNat z) = Encodable.encode z := by
  cases z <;> rfl

lemma primrec_intSum : Primrec (Equiv.intEquivNatSumNat : ℤ → ℕ ⊕ ℕ) :=
  Primrec.encode_iff.1 (Primrec.encode.of_eq fun z => (encode_int_sum z).symm)

lemma primrec_sumInt : Primrec (Equiv.intEquivNatSumNat.symm : ℕ ⊕ ℕ → ℤ) := by
  refine Primrec.encode_iff.1 ?_
  refine Primrec.encode.of_eq fun s => ?_
  rw [← encode_int_sum, Equiv.apply_symm_apply]

/-- An integer as a pair `(a, b)` of naturals standing for `a - b`. -/
def ipair (z : ℤ) : ℕ × ℕ := Sum.elim (fun n => (n, 0)) (fun n => (0, n + 1))
  (Equiv.intEquivNatSumNat z)

lemma ipair_spec (z : ℤ) : ((ipair z).1 : ℤ) - (ipair z).2 = z := by
  cases z with
  | ofNat n => show ((n : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = Int.ofNat n; simp
  | negSucc n => show ((0 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ) = Int.negSucc n; rw [Int.negSucc_eq]; push_cast; ring

lemma primrec_ipair : Primrec ipair :=
  Primrec.sumCasesOn primrec_intSum (Primrec.pair Primrec.snd (Primrec.const 0)).to₂
    (Primrec.pair (Primrec.const 0) (Primrec.succ.comp Primrec.snd)).to₂

/-- The integer `a - b`. -/
def iofPair (p : ℕ × ℕ) : ℤ := Equiv.intEquivNatSumNat.symm
  (if p.2 ≤ p.1 then Sum.inl (p.1 - p.2) else Sum.inr (p.2 - p.1 - 1))

lemma iofPair_spec (p : ℕ × ℕ) : iofPair p = (p.1 : ℤ) - p.2 := by
  unfold iofPair
  split_ifs with h
  · simp [Equiv.intEquivNatSumNat]; omega
  · simp [Equiv.intEquivNatSumNat]; omega

lemma primrec_iofPair : Primrec iofPair :=
  primrec_sumInt.comp (Primrec.ite (Primrec.nat_le.comp Primrec.snd Primrec.fst)
    (Primrec.sumInl.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
    (Primrec.sumInr.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)
      (Primrec.const 1))))

/-- Internal rationals: `(a, b, c)` stands for `(a - b) / (c + 1)`. -/
abbrev Q3 := ℕ × ℕ × ℕ

noncomputable def qv (x : Q3) : ℝ := ((x.1 : ℝ) - x.2.1) / ((x.2.2 : ℝ) + 1)

def ofCode (q : RationalCode) : Q3 := ((ipair q.1).1, (ipair q.1).2, q.2)

def toCode (x : Q3) : RationalCode := (iofPair (x.1, x.2.1), x.2.2)

lemma qv_ofCode (q : RationalCode) : qv (ofCode q) = value q := by
  have h := ipair_spec q.1
  simp only [qv, ofCode, value]
  congr 1
  exact_mod_cast h

lemma value_toCode (x : Q3) : value (toCode x) = qv x := by
  simp only [qv, toCode, value, iofPair_spec]
  push_cast; ring

lemma primrec_ofCode : Primrec ofCode :=
  Primrec.pair (Primrec.fst.comp (primrec_ipair.comp Primrec.fst))
    (Primrec.pair (Primrec.snd.comp (primrec_ipair.comp Primrec.fst)) Primrec.snd)

lemma primrec_toCode : Primrec toCode :=
  Primrec.pair (primrec_iofPair.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)

def qadd (x y : Q3) : Q3 :=
  (x.1 * (y.2.2 + 1) + y.1 * (x.2.2 + 1), x.2.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1),
    (x.2.2 + 1) * (y.2.2 + 1) - 1)

def qneg (x : Q3) : Q3 := (x.2.1, x.1, x.2.2)

def qmul (x y : Q3) : Q3 :=
  (x.1 * y.1 + x.2.1 * y.2.1, x.1 * y.2.1 + x.2.1 * y.1, (x.2.2 + 1) * (y.2.2 + 1) - 1)

/-- Division by a positive `y` (the numerator `y.1 - y.2.1` must be positive). -/
def qdiv (x y : Q3) : Q3 :=
  (x.1 * (y.2.2 + 1), x.2.1 * (y.2.2 + 1), (x.2.2 + 1) * (y.1 - y.2.1) - 1)

/-- The comparison `x < y`. -/
def qlt (x y : Q3) : Prop := x.1 * (y.2.2 + 1) + y.2.1 * (x.2.2 + 1) < y.1 * (x.2.2 + 1) +
  x.2.1 * (y.2.2 + 1)

instance : DecidableRel qlt := fun _ _ => by unfold qlt; infer_instance

lemma qv_qadd (x y : Q3) : qv (qadd x y) = qv x + qv y := by
  simp only [qv, qadd]
  have h : ((x.2.2 + 1) * (y.2.2 + 1) - 1 : ℕ) + (1 : ℝ) = ((x.2.2 : ℝ) + 1) * (y.2.2 + 1) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [h]; push_cast; field_simp; ring

lemma qv_qneg (x : Q3) : qv (qneg x) = - qv x := by
  simp only [qv, qneg]; ring

lemma qv_qmul (x y : Q3) : qv (qmul x y) = qv x * qv y := by
  simp only [qv, qmul]
  have h : ((x.2.2 + 1) * (y.2.2 + 1) - 1 : ℕ) + (1 : ℝ) = ((x.2.2 : ℝ) + 1) * (y.2.2 + 1) := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  rw [h]; push_cast; field_simp; ring

lemma qv_pos_iff (y : Q3) : 0 < qv y ↔ y.2.1 < y.1 := by
  simp only [qv]
  rw [div_pos_iff_of_pos_right (by positivity), sub_pos, Nat.cast_lt]

lemma qv_qdiv (x y : Q3) (hy : 0 < qv y) : qv (qdiv x y) = qv x / qv y := by
  have hy' := (qv_pos_iff y).1 hy
  simp only [qv, qdiv]
  have h : ((x.2.2 + 1) * (y.1 - y.2.1) - 1 : ℕ) + (1 : ℝ) =
      ((x.2.2 : ℝ) + 1) * ((y.1 : ℝ) - y.2.1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))),
      Nat.cast_mul, Nat.cast_sub hy'.le]; push_cast; ring
  have h2 : (y.1 : ℝ) - y.2.1 ≠ 0 := by
    have : (y.2.1 : ℝ) < y.1 := by exact_mod_cast hy'
    linarith
  rw [h]; push_cast; field_simp

lemma qlt_iff (x y : Q3) : qlt x y ↔ qv x < qv y := by
  simp only [qlt, qv]
  rw [div_lt_div_iff₀ (by positivity) (by positivity), ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> nlinarith

lemma primrec_qadd : Primrec₂ qadd := by
  unfold qadd
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_) <;>
  first
  | exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  | exact Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
  | exact Primrec.nat_sub.comp (Primrec.nat_mul.comp
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const 1)

lemma primrec_qneg : Primrec qneg :=
  Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair Primrec.fst (Primrec.snd.comp Primrec.snd))

lemma primrec_qmul : Primrec₂ qmul := by
  unfold qmul
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd)) (Primrec.nat_mul.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  · exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (Primrec.nat_mul.comp
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd))
  · exact Primrec.nat_sub.comp (Primrec.nat_mul.comp
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const 1)

lemma primrec_qdiv : Primrec₂ qdiv := by
  unfold qdiv
  refine Primrec.pair ?_ (Primrec.pair ?_ ?_)
  · exact Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · exact Primrec.nat_sub.comp (Primrec.nat_mul.comp
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.const 1)

lemma primrec_qlt : PrimrecRel qlt := by
  unfold PrimrecRel qlt
  exact Primrec.nat_lt.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))


lemma qv_ofCode' (q : RationalCode) : qv (ofCode q) = value q := qv_ofCode q

/-! ## Enumerating a left cut -/

lemma dom_evaln {f : RationalCode → Part ℕ} (hf : Partrec f) :
    ∃ c : Nat.Partrec.Code, ∀ q : RationalCode,
      (f q).Dom ↔ ∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode q)).isSome := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 hf
  refine ⟨c, fun q => ?_⟩
  have h1 : Nat.Partrec.Code.eval c (Encodable.encode q) = (f q).map Encodable.encode := by
    rw [hc]; dsimp only; rw [Encodable.encodek]; simp
  constructor
  · intro hd
    obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1
      (show Part.get ((f q).map Encodable.encode) hd ∈ Nat.Partrec.Code.eval c (Encodable.encode q)
        by rw [h1]; exact Part.get_mem _)
    exact ⟨s, Option.isSome_iff_exists.2 ⟨_, hs⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have := Nat.Partrec.Code.evaln_sound hx
    rw [h1] at this
    exact (Part.dom_iff_mem.2 ⟨x, this⟩ : ((f q).map Encodable.encode).Dom)

lemma exists_code_btwn {x y : ℝ} (h : x < y) : ∃ q : RationalCode, x < value q ∧ value q < y := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  refine ⟨(r.num, r.den - 1), ?_⟩
  have : value (r.num, r.den - 1) = (r : ℝ) := by
    simp only [value]
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 r.den_nz), Nat.cast_one, sub_add_cancel,
      Rat.cast_def]
  rw [this]; exact ⟨h1, h2⟩

lemma exists_q3_btwn {x y : ℝ} (h : x < y) : ∃ q : Q3, x < qv q ∧ qv q < y := by
  obtain ⟨q, h1, h2⟩ := exists_code_btwn h
  exact ⟨ofCode q, by rw [qv_ofCode]; exact h1, by rw [qv_ofCode]; exact h2⟩

def zero3 : Q3 := (0, 0, 0)

lemma qv_zero3 : qv zero3 = 0 := by simp [qv, zero3]

section Enum
variable (c : Nat.Partrec.Code)

def bstep (N : ℕ) (x : Q3) : Q3 :=
  if (Nat.Partrec.Code.evaln N.unpair.2 c N.unpair.1).isSome = true ∧
      qlt x (ofCode (Denumerable.ofNat RationalCode N.unpair.1))
  then ofCode (Denumerable.ofNat RationalCode N.unpair.1) else x

def bseq (b0 : Q3) : ℕ → Q3
  | 0 => b0
  | N + 1 => bstep c N (bseq b0 N)

lemma primrec_bstep : Primrec₂ (bstep c) := by
  unfold bstep
  refine Primrec.ite (PrimrecPred.and ?_ ?_) ?_ Primrec.snd
  · refine PrimrecRel.comp Primrec.eq ?_ (Primrec.const true)
    exact Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst))
        (Primrec.const c)) (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
  · exact PrimrecRel.comp primrec_qlt Primrec.snd (primrec_ofCode.comp ((Primrec.ofNat _).comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))))
  · exact primrec_ofCode.comp ((Primrec.ofNat _).comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)))

lemma primrec_bseq (b0 : Q3) : Primrec (bseq c b0) := by
  refine (Primrec.nat_rec₁ b0 (primrec_bstep c)).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [bseq]; rw [← ih]

variable {c} {b0 : Q3} {β : ℝ}
  (hc : ∀ q : RationalCode, value q < β ↔
    ∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode q)).isSome)
include hc

lemma bseq_lt (N : ℕ) (hb0 : qv b0 < β) : qv (bseq c b0 N) < β := by
  induction N with
  | zero => simpa [bseq] using hb0
  | succ N ih =>
    simp only [bseq, bstep]
    split_ifs with h
    · rw [qv_ofCode, hc, Denumerable.encode_ofNat]
      exact ⟨_, h.1⟩
    · exact ih

omit hc in
lemma bseq_mono : Monotone fun N => qv (bseq c b0 N) := by
  refine monotone_nat_of_le_succ fun N => ?_
  simp only [bseq, bstep]
  split_ifs with h
  · exact ((qlt_iff _ _).1 h.2).le
  · exact le_rfl

omit hc in
lemma bseq_ge (N : ℕ) : qv b0 ≤ qv (bseq c b0 N) := by
  have := bseq_mono (c := c) (b0 := b0) (Nat.zero_le N)
  simpa [bseq] using this

lemma bseq_exceed {x : ℝ} (hx : x < β) : ∃ N, x < qv (bseq c b0 N) := by
  obtain ⟨q, h1, h2⟩ := exists_code_btwn hx
  obtain ⟨s, hs⟩ := (hc q).1 h2
  refine ⟨Nat.pair (Encodable.encode q) s + 1, ?_⟩
  simp only [bseq, bstep, Nat.unpair_pair, Denumerable.ofNat_encode]
  split_ifs with h
  · rw [qv_ofCode]; exact h1
  · have : ¬ qlt (bseq c b0 (Nat.pair (Encodable.encode q) s)) (ofCode q) := fun h' => h ⟨hs, h'⟩
    rw [qlt_iff, not_lt, qv_ofCode] at this
    linarith

lemma bseq_tendsto (hb0 : qv b0 < β) : Tendsto (fun N => qv (bseq c b0 N)) atTop (𝓝 β) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨N, hN⟩ := bseq_exceed (b0 := b0) hc ha
    exact Filter.eventually_atTop.2 ⟨N, fun n hn => lt_of_lt_of_le hN (bseq_mono hn)⟩
  · exact Filter.Eventually.of_forall fun n => (bseq_lt hc n hb0).trans ha

end Enum


/-! ## Piecewise linear interpolation through nodes -/

noncomputable def lin (u v : ℕ → ℝ) (i : ℕ) (t : ℝ) : ℝ :=
  v i + (v (i + 1) - v i) * (t - u i) / (u (i + 1) - u i)

open Classical in
noncomputable def seg (u : ℕ → ℝ) (t : ℝ) : ℕ :=
  if h : ∃ i, t < u (i + 1) then Nat.find h else 0

noncomputable def pl (u v : ℕ → ℝ) (t : ℝ) : ℝ := if t ≤ u 0 then v 0 else lin u v (seg u t) t

structure PLData (u v : ℕ → ℝ) (β D s : ℝ) : Prop where
  mono : StrictMono u
  vmono : Monotone v
  lt : ∀ i, u i < β
  exceed : ∀ x < β, ∃ i, x < u i
  hold : ∀ i j, i < j → v j - v i ≤ D * (u j - u i) ^ s
  s0 : 0 < s
  s1 : s ≤ 1
  D0 : 0 ≤ D

lemma rpow_swap {a b s : ℝ} (ha : 0 < a) (hab : a ≤ b) (hs : s ≤ 1) :
    b ^ s * a ≤ a ^ s * b := by
  have hb : 0 < b := ha.trans_le hab
  have e1 : a = a ^ s * a ^ (1 - s) := by rw [← Real.rpow_add ha]; simp
  have h3 : a ^ (1 - s) ≤ b ^ (1 - s) := Real.rpow_le_rpow ha.le hab (by linarith)
  have hbs : 0 ≤ b ^ s := Real.rpow_nonneg hb.le s
  have has : 0 ≤ a ^ s := Real.rpow_nonneg ha.le s
  calc b ^ s * a = b ^ s * (a ^ s * a ^ (1 - s)) := by rw [← e1]
    _ ≤ b ^ s * (a ^ s * b ^ (1 - s)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 has) hbs
    _ = a ^ s * (b ^ s * b ^ (1 - s)) := by ring
    _ = a ^ s * b := by rw [← Real.rpow_add hb]; simp

section PL
variable {u v : ℕ → ℝ} {β D s : ℝ}

lemma lin_self (i : ℕ) : lin u v i (u i) = v i := by simp [lin]

lemma lin_succ (H : PLData u v β D s) (i : ℕ) : lin u v i (u (i + 1)) = v (i + 1) := by
  have h : u (i + 1) - u i ≠ 0 := (sub_pos.2 (H.mono (Nat.lt_succ_self i))).ne'
  unfold lin; field_simp; ring

lemma lin_mono (H : PLData u v β D s) (i : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    lin u v i x ≤ lin u v i y := by
  have h : 0 < u (i + 1) - u i := sub_pos.2 (H.mono (Nat.lt_succ_self i))
  have hv : 0 ≤ v (i + 1) - v i := sub_nonneg.2 (H.vmono (Nat.le_succ i))
  unfold lin
  have : (v (i + 1) - v i) * (x - u i) ≤ (v (i + 1) - v i) * (y - u i) :=
    mul_le_mul_of_nonneg_left (by linarith) hv
  have := div_le_div_of_nonneg_right this h.le
  linarith

lemma lin_hold (H : PLData u v β D s) (i : ℕ) {x y : ℝ} (hxy : x ≤ y)
    (hy : y ≤ u (i + 1)) (hx : u i ≤ x) : lin u v i y - lin u v i x ≤ D * (y - x) ^ s := by
  have hΔ : 0 < u (i + 1) - u i := sub_pos.2 (H.mono (Nat.lt_succ_self i))
  have e : lin u v i y - lin u v i x = (v (i + 1) - v i) * (y - x) / (u (i + 1) - u i) := by
    unfold lin; ring
  rw [e]
  rcases eq_or_lt_of_le hxy with h | h
  · subst h; simp [Real.zero_rpow H.s0.ne']
  · have h1 := H.hold i (i + 1) (Nat.lt_succ_self i)
    have h2 := rpow_swap (sub_pos.2 h) (show y - x ≤ u (i + 1) - u i by linarith) H.s1
    rw [div_le_iff₀ hΔ]
    calc (v (i + 1) - v i) * (y - x) ≤ (D * (u (i + 1) - u i) ^ s) * (y - x) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = D * ((u (i + 1) - u i) ^ s * (y - x)) := by ring
      _ ≤ D * ((y - x) ^ s * (u (i + 1) - u i)) := mul_le_mul_of_nonneg_left h2 H.D0
      _ = D * (y - x) ^ s * (u (i + 1) - u i) := by ring

open Classical in
lemma seg_spec (H : PLData u v β D s) {t : ℝ} (ht0 : u 0 < t) (htβ : t < β) :
    u (seg u t) ≤ t ∧ t < u (seg u t + 1) := by
  have hex : ∃ i, t < u (i + 1) := by
    obtain ⟨i, hi⟩ := H.exceed t htβ
    cases i with
    | zero => exact absurd hi (not_lt.2 ht0.le)
    | succ i => exact ⟨i, hi⟩
  unfold seg; rw [dif_pos hex]
  refine ⟨?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; exact ht0.le
  · have := Nat.find_min hex (Nat.sub_lt h one_pos)
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h.ne')] at this
    exact not_lt.1 this

lemma pl_eq (H : PLData u v β D s) {i : ℕ} {t : ℝ} (hit : u i ≤ t) (hti : t ≤ u (i + 1)) :
    pl u v t = lin u v i t := by
  unfold pl
  split_ifs with h0
  · have hi : i = 0 := by
      by_contra hne
      have := H.mono (Nat.pos_of_ne_zero hne)
      linarith
    subst hi
    rw [le_antisymm h0 hit, lin_self]
  · push Not at h0
    have hβ : t < β := lt_of_le_of_lt hti (H.lt _)
    obtain ⟨h1, h2⟩ := seg_spec H h0 hβ
    rcases lt_trichotomy i (seg u t) with hij | hij | hij
    · have hle : u (i + 1) ≤ u (seg u t) := H.mono.monotone (Nat.succ_le_of_lt hij)
      have ht : t = u (i + 1) := le_antisymm hti (hle.trans h1)
      have hj : seg u t = i + 1 := by
        by_contra hne
        have : u (i + 1) < u (seg u t) := H.mono (lt_of_le_of_ne (Nat.succ_le_of_lt hij) (Ne.symm hne))
        linarith
      rw [hj, ht, lin_self, lin_succ H]
    · rw [hij]
    · have := H.mono.monotone (Nat.succ_le_of_lt hij)
      linarith

lemma cover (H : PLData u v β D s) {t : ℝ} (ht0 : u 0 ≤ t) (htβ : t < β) :
    ∃ i, u i ≤ t ∧ t < u (i + 1) := by
  rcases eq_or_lt_of_le ht0 with h | h
  · refine ⟨0, by rw [← h], ?_⟩
    rw [← h]; exact H.mono (Nat.lt_succ_self 0)
  · exact ⟨_, seg_spec H h htβ⟩

lemma pl_low {t : ℝ} (ht : t ≤ u 0) : pl u v t = v 0 := by
  unfold pl; rw [if_pos ht]

lemma lin_bounds (H : PLData u v β D s) {i : ℕ} {t : ℝ} (hit : u i ≤ t) (hti : t ≤ u (i + 1)) :
    v i ≤ lin u v i t ∧ lin u v i t ≤ v (i + 1) := by
  constructor
  · have := lin_mono H i hit; rwa [lin_self] at this
  · have := lin_mono H i hti; rwa [lin_succ H] at this

lemma pl_u (H : PLData u v β D s) (i : ℕ) : pl u v (u i) = v i := by
  rw [pl_eq H le_rfl (H.mono.monotone (Nat.le_succ i)), lin_self]

lemma pl_ge (H : PLData u v β D s) {t : ℝ} (ht : t < β) : v 0 ≤ pl u v t := by
  by_cases h : t ≤ u 0
  · rw [pl_low h]
  · push Not at h
    obtain ⟨i, h1, h2⟩ := cover H h.le ht
    rw [pl_eq H h1 h2.le]
    exact (H.vmono (Nat.zero_le i)).trans (lin_bounds H h1 h2.le).1

lemma pl_lt (H : PLData u v β D s) {α : ℝ} (hvα : ∀ i, v i < α) {t : ℝ} (ht : t < β) :
    pl u v t < α := by
  by_cases h : t ≤ u 0
  · rw [pl_low h]; exact hvα 0
  · push Not at h
    obtain ⟨i, h1, h2⟩ := cover H h.le ht
    rw [pl_eq H h1 h2.le]
    exact (lin_bounds H h1 h2.le).2.trans_lt (hvα _)

lemma pl_mono (H : PLData u v β D s) {x y : ℝ} (hxy : x ≤ y) (hy : y < β) :
    pl u v x ≤ pl u v y := by
  by_cases hx : x ≤ u 0
  · rw [pl_low hx]; exact pl_ge H hy
  · push Not at hx
    obtain ⟨i, hi1, hi2⟩ := cover H hx.le (lt_of_le_of_lt hxy hy)
    obtain ⟨j, hj1, hj2⟩ := cover H (hx.le.trans hxy) hy
    rw [pl_eq H hi1 hi2.le, pl_eq H hj1 hj2.le]
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (lin_bounds H hi1 hi2.le).2.trans ((H.vmono (Nat.succ_le_of_lt hij)).trans
        (lin_bounds H hj1 hj2.le).1)
    · exact lin_mono H i hxy
    · have := H.mono.monotone (Nat.succ_le_of_lt hij)
      linarith

lemma pl_hold_pos (H : PLData u v β D s) {x y : ℝ} (hx : u 0 ≤ x) (hxy : x ≤ y) (hy : y < β) :
    pl u v y - pl u v x ≤ 3 * D * (y - x) ^ s := by
  obtain ⟨i, hi1, hi2⟩ := cover H hx (lt_of_le_of_lt hxy hy)
  obtain ⟨j, hj1, hj2⟩ := cover H (hx.trans hxy) hy
  rw [pl_eq H hi1 hi2.le, pl_eq H hj1 hj2.le]
  have hnn : 0 ≤ D * (y - x) ^ s := mul_nonneg H.D0 (Real.rpow_nonneg (by linarith) s)
  have mono_r : ∀ a, 0 ≤ a → a ≤ y - x → D * a ^ s ≤ D * (y - x) ^ s := fun a ha hab =>
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab H.s0.le) H.D0
  rcases lt_trichotomy i j with hij | rfl | hij
  · have hle : u (i + 1) ≤ u j := H.mono.monotone (Nat.succ_le_of_lt hij)
    have t1 := lin_hold H j hj1 hj2.le le_rfl
    rw [lin_self] at t1
    have t3 := lin_hold H i hi2.le le_rfl hi1
    rw [lin_succ H] at t3
    have t2 : v j - v (i + 1) ≤ D * (u j - u (i + 1)) ^ s := by
      rcases (Nat.succ_le_of_lt hij).eq_or_lt with h | h
      · rw [← h]; simp only [sub_self]
        exact mul_nonneg H.D0 (Real.rpow_nonneg le_rfl s)
      · exact H.hold _ _ h
    have m1 := mono_r (y - u j) (by linarith) (by linarith)
    have m2 := mono_r (u j - u (i + 1)) (by linarith) (by linarith)
    have m3 := mono_r (u (i + 1) - x) (by linarith) (by linarith)
    linarith
  · have := lin_hold H i hxy hj2.le hi1
    linarith
  · have := H.mono.monotone (Nat.succ_le_of_lt hij)
    linarith

lemma pl_hold (H : PLData u v β D s) {x y : ℝ} (hxy : x ≤ y) (hy : y < β) :
    pl u v y - pl u v x ≤ 3 * D * (y - x) ^ s := by
  by_cases hx : u 0 ≤ x
  · exact pl_hold_pos H hx hxy hy
  · push Not at hx
    rw [pl_low hx.le]
    by_cases hy0 : y ≤ u 0
    · rw [pl_low hy0, sub_self]
      exact mul_nonneg (by linarith [H.D0]) (Real.rpow_nonneg (by linarith) s)
    · push Not at hy0
      have := pl_hold_pos H le_rfl hy0.le hy
      rw [pl_low le_rfl] at this
      have h2 : 3 * D * (y - u 0) ^ s ≤ 3 * D * (y - x) ^ s :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) H.s0.le)
          (by linarith [H.D0])
      linarith

lemma pl_abs (H : PLData u v β D s) {x y : ℝ} (hx : x < β) (hy : y < β) :
    |pl u v x - pl u v y| ≤ 3 * D * |x - y| ^ s := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (pl_mono H h hy)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h)]
    exact pl_hold H h hy
  · rw [abs_of_nonneg (sub_nonneg.2 (pl_mono H h hx)), abs_of_nonneg (sub_nonneg.2 h)]
    exact pl_hold H h hx

lemma pl_tendsto (H : PLData u v β D s) {α : ℝ} (hvα : ∀ i, v i < α)
    (hvt : Tendsto v atTop (𝓝 α)) : Tendsto (pl u v) (𝓝[Set.Iio β] β) (𝓝 α) := by
  have hD : ∀ᶠ t in 𝓝[Set.Iio β] β, t ∈ Set.Iio β := self_mem_nhdsWithin
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨i, hi⟩ := (hvt.eventually (lt_mem_nhds ha)).exists
    have h2 : ∀ᶠ t in 𝓝[Set.Iio β] β, u i < t :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (H.lt i))
    filter_upwards [hD, h2] with t ht1 ht2
    calc a < v i := hi
      _ = pl u v (u i) := (pl_u H i).symm
      _ ≤ pl u v t := pl_mono H ht2.le ht1
  · filter_upwards [hD] with t ht
    exact (pl_lt H hvα ht).trans ha

end PL


/-! ## Choosing the nodes -/

def one3 : Q3 := (1, 0, 0)

lemma qv_one3 : qv one3 = 1 := by simp [qv, one3]

def qpow (x : Q3) : ℕ → Q3
  | 0 => one3
  | n + 1 => qmul (qpow x n) x

lemma qv_qpow (x : Q3) (n : ℕ) : qv (qpow x n) = qv x ^ n := by
  induction n with
  | zero => simp [qpow, qv_one3]
  | succ n ih => simp only [qpow, qv_qmul, ih, pow_succ]

lemma primrec_qpow : Primrec₂ qpow := by
  refine (Primrec.nat_rec (f := fun _ : Q3 => one3) (g := fun x p => qmul p.2 x)
    (Primrec.const one3) (primrec_qmul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq fun x n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [qpow]; rw [← ih]

def natQ (d : ℕ) : Q3 := (d, 0, 0)

lemma qv_natQ (d : ℕ) : qv (natQ d) = d := by simp [qv, natQ]

lemma foldr_all {γ : Type*} (b : γ → Bool) (l : List γ) :
    l.foldr (fun p acc => b p && acc) true = true ↔ ∀ p ∈ l, b p = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.foldr, ih]

lemma list_eventually {γ : Type*} {l : List γ} {Q : γ → ℕ → Prop}
    (h : ∀ p ∈ l, ∀ᶠ N in atTop, Q p N) : ∀ᶠ N in atTop, ∀ p ∈ l, Q p N := by
  induction l with
  | nil => exact Filter.Eventually.of_forall fun _ p hp => absurd hp (List.not_mem_nil)
  | cons a l ih =>
    filter_upwards [h a List.mem_cons_self, ih fun p hp => h p (List.mem_cons_of_mem a hp)]
      with N h1 h2 p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1
    · exact h2 p hp

/-- The test that a candidate `(y, x)` may follow the node list `h`. -/
def okb (d k : ℕ) (a : List (Q3 × Q3) × Q3 × Q3) : Bool :=
  decide (qlt a.1.headI.1 a.2.1) && decide (qlt a.1.headI.2 a.2.2) &&
    a.1.foldr (fun p acc => decide (qlt (qpow (qadd a.2.2 (qneg p.2)) k)
      (qmul (natQ d) (qadd a.2.1 (qneg p.1)))) && acc) true

lemma okb_iff (d k : ℕ) (h : List (Q3 × Q3)) (y x : Q3) :
    okb d k (h, y, x) = true ↔ qv h.headI.1 < qv y ∧ qv h.headI.2 < qv x ∧
      ∀ p ∈ h, (qv x - qv p.2) ^ k < d * (qv y - qv p.1) := by
  unfold okb
  simp only [Bool.and_eq_true, decide_eq_true_eq, foldr_all, qlt_iff, qv_qpow, qv_qadd,
    qv_qneg, qv_qmul, qv_natQ, ← sub_eq_add_neg, and_assoc]

lemma primrec_okb (d k : ℕ) : Primrec (okb d k) := by
  unfold okb
  refine Primrec.and.comp (Primrec.and.comp ?_ ?_) ?_
  · exact primrec_qlt.decide.comp (Primrec.fst.comp (Primrec.list_headI.comp Primrec.fst))
      (Primrec.fst.comp Primrec.snd)
  · exact primrec_qlt.decide.comp (Primrec.snd.comp (Primrec.list_headI.comp Primrec.fst))
      (Primrec.snd.comp Primrec.snd)
  · refine Primrec.list_foldr (f := fun a : List (Q3 × Q3) × Q3 × Q3 => a.1)
      (g := fun _ => true) (h := fun a (p : (Q3 × Q3) × Bool) =>
        decide (qlt (qpow (qadd a.2.2 (qneg p.1.2)) k) (qmul (natQ d) (qadd a.2.1 (qneg p.1.1))))
          && p.2) Primrec.fst (Primrec.const true) ?_
    refine Primrec.and.comp ?_ (Primrec.snd.comp Primrec.snd)
    refine primrec_qlt.decide.comp ?_ ?_
    · exact primrec_qpow.comp (primrec_qadd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (primrec_qneg.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))) (Primrec.const k)
    · exact primrec_qmul.comp (Primrec.const (natQ d)) (primrec_qadd.comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (primrec_qneg.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))))

section Nodes
variable (c : Nat.Partrec.Code) (b0 : Q3) (f : RationalCode → Part RationalCode) (d k : ℕ) (L : Q3)

open Classical in
noncomputable def fr (N : ℕ) : RationalCode :=
  if h : (f (toCode (bseq c b0 N))).Dom then (f (toCode (bseq c b0 N))).get h else (0, 0)

noncomputable def fq (N : ℕ) : Q3 := ofCode (fr c b0 f N)

noncomputable def v0q : Q3 := if qlt (fq c b0 f 0) L then L else fq c b0 f 0

open Classical in
noncomputable def nextN (h : List (Q3 × Q3)) : ℕ :=
  if H : ∃ N, okb d k (h, bseq c b0 N, fq c b0 f N) = true then Nat.find H else 0

noncomputable def hist : ℕ → List (Q3 × Q3)
  | 0 => [(b0, v0q c b0 f L)]
  | n + 1 => (bseq c b0 (nextN c b0 f d k (hist n)), fq c b0 f (nextN c b0 f d k (hist n))) :: hist n

noncomputable def node (i : ℕ) : Q3 × Q3 := (hist c b0 f d k L i).headI

lemma rfind_some_eq (p : ℕ → Bool) (H : ∃ N, p N = true) :
    Nat.rfind (fun N => Part.some (p N)) = Part.some (@Nat.find _ (Classical.decPred _) H) := by
  refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨?_, fun hm => ?_⟩)
  · simpa using @Nat.find_spec _ (Classical.decPred _) H
  · have := @Nat.find_min _ (Classical.decPred _) H _ hm
    simpa using this

lemma computable_fq (hf : Partrec f)
    (hdom : ∀ N, (f (toCode (bseq c b0 N))).Dom) : Computable (fq c b0 f) := by
  have h1 : Computable (fr c b0 f) := by
    refine Partrec.of_eq_tot (hf.comp (primrec_toCode.comp (primrec_bseq c b0)).to_comp) fun N => ?_
    simp only [fr, dif_pos (hdom N)]
    exact Part.get_mem _
  exact primrec_ofCode.to_comp.comp h1

lemma computable_hist (hf : Partrec f) (hdom : ∀ N, (f (toCode (bseq c b0 N))).Dom)
    (hex : ∀ n, ∃ N, okb d k (hist c b0 f d k L n, bseq c b0 N, fq c b0 f N) = true) :
    Computable (hist c b0 f d k L) := by
  have hfq := computable_fq c b0 f hf hdom
  have hP : Computable₂ fun (h : List (Q3 × Q3)) (N : ℕ) => okb d k (h, bseq c b0 N, fq c b0 f N) :=
    (primrec_okb d k).to_comp.comp (Computable.pair Computable.fst (Computable.pair
      ((primrec_bseq c b0).to_comp.comp Computable.snd) (hfq.comp Computable.snd)))
  have hstep : Partrec fun (h : List (Q3 × Q3)) =>
      (Nat.rfind fun N => Part.some (okb d k (h, bseq c b0 N, fq c b0 f N))).map
        fun N => (bseq c b0 N, fq c b0 f N) :: h := by
    refine Partrec.map (Partrec.rfind hP.partrec₂) ?_
    exact Computable.list_cons.comp (Computable.pair ((primrec_bseq c b0).to_comp.comp Computable.snd)
      (hfq.comp Computable.snd)) Computable.fst
  have hrec := Partrec.nat_rec (f := fun n : ℕ => n) (g := fun _ => Part.some [(b0, v0q c b0 f L)])
    (h := fun _ p => (Nat.rfind fun N => Part.some (okb d k (p.2, bseq c b0 N, fq c b0 f N))).map
        fun N => (bseq c b0 N, fq c b0 f N) :: p.2)
    Computable.id (Computable.const _).partrec (hstep.comp (Computable.snd.comp Computable.snd))
  refine Partrec.of_eq_tot hrec fun n => ?_
  induction n with
  | zero => exact Part.mem_some _
  | succ n ih =>
    simp only
    rw [Part.eq_some_iff.2 ih, Part.bind_some]
    have := rfind_some_eq (fun N => okb d k (hist c b0 f d k L n, bseq c b0 N, fq c b0 f N)) (hex n)
    rw [this, Part.map_some]
    simp only [hist, nextN, dif_pos (hex n)]
    convert Part.mem_some _

end Nodes


/-! ## Properties of the nodes -/

lemma gap_tendsto {α β : ℝ} {d k : ℕ} (hk : k ≠ 0) {a b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 β)) (ha : ∀ N, a N < α) (hg : ∀ N, (α - a N) ^ k < d * (β - b N)) :
    Tendsto a atTop (𝓝 α) := by
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · have hε : 0 < (α - a') ^ k := pow_pos (sub_pos.2 ha') k
    have ht : Tendsto (fun N => (d : ℝ) * (β - b N)) atTop (𝓝 ((d : ℝ) * (β - β))) :=
      (tendsto_const_nhds.sub hb).const_mul _
    rw [sub_self, mul_zero] at ht
    filter_upwards [ht.eventually_lt_const hε] with N hN
    have h1 : (α - a N) ^ k < (α - a') ^ k := (hg N).trans hN
    have h2 := (pow_lt_pow_iff_left₀ (sub_pos.2 (ha N)).le (sub_pos.2 ha').le hk).1 h1
    linarith
  · exact Filter.Eventually.of_forall fun N => (ha N).trans ha'

structure Hyp (c : Nat.Partrec.Code) (b0 : Q3) (f : RationalCode → Part RationalCode) (L : Q3) (α β : ℝ) (d k : ℕ) :
    Prop where
  hc : ∀ q : RationalCode, value q < β ↔
    ∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode q)).isSome
  hb0 : qv b0 < β
  hL : qv L < α
  hk : 0 < k
  hd : 0 < d
  hq : ∀ q, value q < β → ∃ r ∈ f q, value r < α ∧ (α - value r) ^ k < d * (β - value q)
  hf : Partrec f

def Valid (α β : ℝ) (d k : ℕ) (h : List (Q3 × Q3)) : Prop :=
  h ≠ [] ∧ ∀ p ∈ h, qv p.1 < β ∧ qv p.2 < α ∧ (α - qv p.2) ^ k < d * (β - qv p.1) ∧
    qv p.1 ≤ qv h.headI.1 ∧ qv p.2 ≤ qv h.headI.2

section NodeProps
variable {c : Nat.Partrec.Code} {b0 : Q3} {f : RationalCode → Part RationalCode} {L : Q3} {α β : ℝ}
  {d k : ℕ}
  (H : Hyp c b0 f L α β d k)
include H

lemma hdom (N : ℕ) : (f (toCode (bseq c b0 N))).Dom := by
  obtain ⟨r, hr, -⟩ := H.hq _ (by rw [value_toCode]; exact bseq_lt H.hc N H.hb0)
  exact Part.dom_iff_mem.2 ⟨r, hr⟩

lemma fq_spec (N : ℕ) : qv (fq c b0 f N) < α ∧ (α - qv (fq c b0 f N)) ^ k < d * (β - qv (bseq c b0 N)) := by
  obtain ⟨r, hr, h1, h2⟩ := H.hq _ (by rw [value_toCode]; exact bseq_lt H.hc N H.hb0)
  have : fr c b0 f N = r := by
    simp only [fr, dif_pos (hdom H N)]
    exact Part.mem_unique (Part.get_mem _) hr
  simp only [fq, qv_ofCode, this]
  rw [value_toCode] at h2
  exact ⟨h1, h2⟩

lemma fq_tendsto : Tendsto (fun N => qv (fq c b0 f N)) atTop (𝓝 α) :=
  gap_tendsto H.hk.ne' (bseq_tendsto H.hc H.hb0) (fun N => (fq_spec H N).1) (fun N => (fq_spec H N).2)

omit H in
lemma headI_mem' {h : List (Q3 × Q3)} (hne : h ≠ []) : h.headI ∈ h := by
  obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil hne
  simp

lemma valid_exists {h : List (Q3 × Q3)} (hV : Valid α β d k h) :
    ∃ N, okb d k (h, bseq c b0 N, fq c b0 f N) = true := by
  obtain ⟨hne, hv⟩ := hV
  obtain ⟨hb1, hb2, -⟩ := hv _ (headI_mem' hne)
  have hbt := bseq_tendsto H.hc H.hb0
  have hft := fq_tendsto H
  have E1 := hbt.eventually_const_lt hb1
  have E2 := hft.eventually_const_lt hb2
  have E3 : ∀ p ∈ h, ∀ᶠ N in atTop,
      (qv (fq c b0 f N) - qv p.2) ^ k < d * (qv (bseq c b0 N) - qv p.1) := by
    intro p hp
    obtain ⟨-, -, h3, -⟩ := hv p hp
    have ht : Tendsto (fun N => (d : ℝ) * (qv (bseq c b0 N) - qv p.1) - (qv (fq c b0 f N) - qv p.2) ^ k)
        atTop (𝓝 ((d : ℝ) * (β - qv p.1) - (α - qv p.2) ^ k)) :=
      ((hbt.sub_const _).const_mul _).sub ((hft.sub_const _).pow k)
    filter_upwards [ht.eventually_const_lt (sub_pos.2 h3)] with N hN
    linarith
  obtain ⟨N, hN1, hN2, hN3⟩ := (E1.and (E2.and (list_eventually E3))).exists
  exact ⟨N, (okb_iff d k h _ _).2 ⟨hN1, hN2, hN3⟩⟩

omit H in
lemma valid_step {h : List (Q3 × Q3)} {y x : Q3} (hV : Valid α β d k h)
    (hok : okb d k (h, y, x) = true) (hy : qv y < β) (hx : qv x < α)
    (hg : (α - qv x) ^ k < d * (β - qv y)) : Valid α β d k ((y, x) :: h) := by
  obtain ⟨hne, hv⟩ := hV
  obtain ⟨h1, h2, -⟩ := (okb_iff d k h y x).1 hok
  refine ⟨List.cons_ne_nil _ _, fun p hp => ?_⟩
  simp only [List.headI_cons]
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨hy, hx, hg, le_rfl, le_rfl⟩
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hv p hp
    exact ⟨a1, a2, a3, a4.trans h1.le, a5.trans h2.le⟩

omit H in
lemma nextN_spec {h : List (Q3 × Q3)} (hex : ∃ N, okb d k (h, bseq c b0 N, fq c b0 f N) = true) :
    okb d k (h, bseq c b0 (nextN c b0 f d k h), fq c b0 f (nextN c b0 f d k h)) = true := by
  unfold nextN; rw [dif_pos hex]; exact Nat.find_spec hex

lemma v0q_spec : qv L ≤ qv (v0q c b0 f L) ∧ qv (v0q c b0 f L) < α ∧
    (α - qv (v0q c b0 f L)) ^ k < d * (β - qv b0) := by
  have h0 := fq_spec H 0
  simp only [bseq] at h0
  unfold v0q
  split_ifs with h
  · rw [qlt_iff] at h
    refine ⟨le_rfl, H.hL, ?_⟩
    exact (pow_lt_pow_left₀ (by linarith) (by linarith [H.hL]) H.hk.ne').trans h0.2
  · rw [qlt_iff, not_lt] at h
    exact ⟨h, h0.1, h0.2⟩

lemma valid_hist (n : ℕ) : Valid α β d k (hist c b0 f d k L n) := by
  induction n with
  | zero =>
    obtain ⟨a1, a2, a3⟩ := v0q_spec H
    refine ⟨List.cons_ne_nil _ _, fun p hp => ?_⟩
    simp only [hist, List.mem_singleton] at hp
    subst hp
    exact ⟨H.hb0, a2, a3, le_rfl, le_rfl⟩
  | succ n ih =>
    have hex := valid_exists H ih
    have hs := fq_spec H (nextN c b0 f d k (hist c b0 f d k L n))
    exact valid_step ih (nextN_spec hex) (bseq_lt H.hc _ H.hb0) hs.1 hs.2

omit H in
lemma hist_succ (n : ℕ) : hist c b0 f d k L (n + 1) = node c b0 f d k L (n + 1) :: hist c b0 f d k L n := rfl

omit H in
lemma node_zero : node c b0 f d k L 0 = (b0, v0q c b0 f L) := rfl

omit H in
lemma node_succ (n : ℕ) : node c b0 f d k L (n + 1) =
    (bseq c b0 (nextN c b0 f d k (hist c b0 f d k L n)), fq c b0 f (nextN c b0 f d k (hist c b0 f d k L n))) := rfl

omit H in
lemma mem_hist {j n : ℕ} (hjn : j ≤ n) : node c b0 f d k L j ∈ hist c b0 f d k L n := by
  induction n with
  | zero =>
    rw [Nat.le_zero.1 hjn, node_zero]; simp [hist]
  | succ n ih =>
    rw [hist_succ]
    rcases (Nat.le_succ_iff.1 hjn) with h | h
    · exact List.mem_cons_of_mem _ (ih h)
    · rw [h]; exact List.mem_cons_self

lemma node_ok (n : ℕ) :
    okb d k (hist c b0 f d k L n, (node c b0 f d k L (n + 1)).1, (node c b0 f d k L (n + 1)).2) = true := by
  rw [node_succ]
  exact nextN_spec (valid_exists H (valid_hist H n))

noncomputable def uu (c : Nat.Partrec.Code) (b0 : Q3) (f : RationalCode → Part RationalCode) (d k : ℕ) (L : Q3)
    (i : ℕ) : ℝ := qv (node c b0 f d k L i).1

noncomputable def vv (c : Nat.Partrec.Code) (b0 : Q3) (f : RationalCode → Part RationalCode) (d k : ℕ) (L : Q3)
    (i : ℕ) : ℝ := qv (node c b0 f d k L i).2

lemma node_valid (i : ℕ) : uu c b0 f d k L i < β ∧ vv c b0 f d k L i < α ∧
    (α - vv c b0 f d k L i) ^ k < d * (β - uu c b0 f d k L i) := by
  obtain ⟨-, hv⟩ := valid_hist H i
  obtain ⟨a1, a2, a3, -⟩ := hv _ (mem_hist (le_refl i))
  exact ⟨a1, a2, a3⟩

lemma node_rel (n : ℕ) : uu c b0 f d k L n < uu c b0 f d k L (n + 1) ∧ vv c b0 f d k L n < vv c b0 f d k L (n + 1) ∧
    ∀ j ≤ n, (vv c b0 f d k L (n + 1) - vv c b0 f d k L j) ^ k < d * (uu c b0 f d k L (n + 1) - uu c b0 f d k L j) := by
  obtain ⟨h1, h2, h3⟩ := (okb_iff d k _ _ _).1 (node_ok H n)
  exact ⟨h1, h2, fun j hj => h3 _ (mem_hist hj)⟩

lemma uu_strict : StrictMono (uu c b0 f d k L) := strictMono_nat_of_lt_succ fun n => (node_rel H n).1

lemma vv_strict : StrictMono (vv c b0 f d k L) := strictMono_nat_of_lt_succ fun n => (node_rel H n).2.1

omit H in
lemma uu_zero : uu c b0 f d k L 0 = qv b0 := by simp [uu, node_zero]

lemma vv_zero : qv L ≤ vv c b0 f d k L 0 := by
  simp only [vv, node_zero]; exact (v0q_spec H).1

lemma uu_ge (i : ℕ) : qv (bseq c b0 i) ≤ uu c b0 f d k L i := by
  induction i with
  | zero => simp [bseq, uu_zero]
  | succ n ih =>
    have hlt := (node_rel H n).1
    have e : uu c b0 f d k L (n + 1) = qv (bseq c b0 (nextN c b0 f d k (hist c b0 f d k L n))) := by
      simp [uu, node_succ]
    rw [e] at hlt ⊢
    have : n + 1 ≤ nextN c b0 f d k (hist c b0 f d k L n) := by
      by_contra hne
      push Not at hne
      have := bseq_mono (c := c) (b0 := b0) (Nat.lt_succ_iff.1 hne)
      linarith
    exact bseq_mono this

lemma uu_tendsto : Tendsto (uu c b0 f d k L) atTop (𝓝 β) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (bseq_tendsto H.hc H.hb0) tendsto_const_nhds
    (uu_ge H) (fun i => (node_valid H i).1.le)

lemma vv_tendsto : Tendsto (vv c b0 f d k L) atTop (𝓝 α) :=
  gap_tendsto H.hk.ne' (uu_tendsto H) (fun i => (node_valid H i).2.1) (fun i => (node_valid H i).2.2)

lemma vv_hold {i j : ℕ} (hij : i < j) :
    (vv c b0 f d k L j - vv c b0 f d k L i) ^ k < d * (uu c b0 f d k L j - uu c b0 f d k L i) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact (node_rel H n).2.2 i (by omega)

lemma pldata : PLData (uu c b0 f d k L) (vv c b0 f d k L) β
    (((d : ℝ) * (α - qv L)) ^ (((k + 1 : ℕ) : ℝ)⁻¹)) (((k + 1 : ℕ) : ℝ)⁻¹) where
  mono := uu_strict H
  vmono := (vv_strict H).monotone
  lt i := (node_valid H i).1
  exceed x hx := ((uu_tendsto H).eventually (lt_mem_nhds hx)).exists
  hold i j hij := by
    have h := vv_hold H hij
    have hpos : 0 ≤ vv c b0 f d k L j - vv c b0 f d k L i :=
      sub_nonneg.2 ((vv_strict H).monotone hij.le)
    have hu : 0 ≤ uu c b0 f d k L j - uu c b0 f d k L i :=
      sub_nonneg.2 ((uu_strict H).monotone hij.le)
    have hM : vv c b0 f d k L j - vv c b0 f d k L i ≤ α - qv L := by
      have h1 := (node_valid H j).2.1
      have h2 := (vv_strict H).monotone (Nat.zero_le i)
      have h3 := vv_zero H
      linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hML : 0 ≤ α - qv L := by linarith [H.hL]
    have hk1 : (vv c b0 f d k L j - vv c b0 f d k L i) ^ (k + 1) ≤
        ((d : ℝ) * (α - qv L)) * (uu c b0 f d k L j - uu c b0 f d k L i) := by
      rw [pow_succ]
      calc (vv c b0 f d k L j - vv c b0 f d k L i) ^ k * (vv c b0 f d k L j - vv c b0 f d k L i)
          ≤ ((d : ℝ) * (uu c b0 f d k L j - uu c b0 f d k L i)) * (α - qv L) :=
            mul_le_mul h.le hM hpos (mul_nonneg hd0 hu)
        _ = ((d : ℝ) * (α - qv L)) * (uu c b0 f d k L j - uu c b0 f d k L i) := by ring
    calc vv c b0 f d k L j - vv c b0 f d k L i
        = ((vv c b0 f d k L j - vv c b0 f d k L i) ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast hpos (Nat.succ_ne_zero k)).symm
      _ ≤ (((d : ℝ) * (α - qv L)) * (uu c b0 f d k L j - uu c b0 f d k L i)) ^
            (((k + 1 : ℕ) : ℝ)⁻¹) :=
          Real.rpow_le_rpow (pow_nonneg hpos _) hk1 (by positivity)
      _ = ((d : ℝ) * (α - qv L)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) *
            (uu c b0 f d k L j - uu c b0 f d k L i) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
          Real.mul_rpow (mul_nonneg hd0 hML) hu
  s0 := by positivity
  s1 := inv_le_one_of_one_le₀ (by norm_num)
  D0 := by have := H.hL; have : (0 : ℝ) ≤ d := Nat.cast_nonneg _; positivity

lemma s_lt_one : (((k + 1 : ℕ) : ℝ)⁻¹) < 1 := by
  have := H.hk
  have h2 : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 this
    push_cast; linarith
  exact inv_lt_one_of_one_lt₀ h2

lemma D_pos : 0 < ((d : ℝ) * (α - qv L)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) := by
  have h1 : (0 : ℝ) < d := Nat.cast_pos.2 H.hd
  have h2 : 0 < α - qv L := by linarith [H.hL]
  positivity

end NodeProps


/-! ## The approximation list for the interpolant -/

def qleb (x y : Q3) : Bool := !decide (qlt y x)

lemma qleb_iff (x y : Q3) : qleb x y = true ↔ qv x ≤ qv y := by
  simp [qleb, qlt_iff]

lemma primrec_qleb : Primrec₂ qleb :=
  Primrec.not.comp (primrec_qlt.decide.comp Primrec.snd Primrec.fst)

def qlin (n0 n1 : Q3 × Q3) (a : Q3) : Q3 :=
  qadd n0.2 (qdiv (qmul (qadd n1.2 (qneg n0.2)) (qadd a (qneg n0.1))) (qadd n1.1 (qneg n0.1)))

lemma qv_qlin (n0 n1 : Q3 × Q3) (a : Q3) (h : qv n0.1 < qv n1.1) :
    qv (qlin n0 n1 a) = qv n0.2 + (qv n1.2 - qv n0.2) * (qv a - qv n0.1) / (qv n1.1 - qv n0.1) := by
  have hpos : 0 < qv (qadd n1.1 (qneg n0.1)) := by rw [qv_qadd, qv_qneg]; linarith
  simp only [qlin, qv_qadd, qv_qdiv _ _ hpos, qv_qmul, qv_qneg, ← sub_eq_add_neg]

lemma primrec_qlin : Primrec fun x : (Q3 × Q3) × (Q3 × Q3) × Q3 => qlin x.1 x.2.1 x.2.2 := by
  unfold qlin
  refine primrec_qadd.comp (Primrec.snd.comp Primrec.fst) (primrec_qdiv.comp ?_ ?_)
  · exact primrec_qmul.comp (primrec_qadd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (primrec_qneg.comp (Primrec.snd.comp Primrec.fst)))
      (primrec_qadd.comp (Primrec.snd.comp Primrec.snd)
      (primrec_qneg.comp (Primrec.fst.comp Primrec.fst)))
  · exact primrec_qadd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (primrec_qneg.comp (Primrec.fst.comp Primrec.fst))

def epsQ (m : ℕ) : Q3 := (1, 0, m)

lemma qv_epsQ (m : ℕ) : qv (epsQ m) = 1 / ((m : ℝ) + 1) := by simp [qv, epsQ]

lemma primrec_epsQ : Primrec epsQ :=
  Primrec.pair (Primrec.const 1) (Primrec.pair (Primrec.const 0) Primrec.id)

lemma comp_gval (nd : ℕ → Q3 × Q3) (hn : Computable nd) (z w : Q3) :
    Computable fun p : ℕ × Q3 => bif qleb p.2 w then z else qlin (nd p.1) (nd (p.1 + 1)) p.2 := by
  have hs : Computable fun p : ℕ × Q3 => p.1 + 1 := Computable.succ.comp Computable.fst
  have h1 : Computable fun p : ℕ × Q3 => nd p.1 := hn.comp Computable.fst
  have h2 : Computable fun p : ℕ × Q3 => nd (p.1 + 1) := hn.comp hs
  have h5 : Computable fun p : ℕ × Q3 => qleb p.2 w :=
    primrec_qleb.to_comp.comp Computable.snd (Computable.const w)
  have h3 : Computable fun p : ℕ × Q3 => (nd p.1, nd (p.1 + 1), p.2) :=
    Computable.pair h1 (Computable.pair h2 Computable.snd)
  have h4 : Computable fun p : ℕ × Q3 => qlin (nd p.1) (nd (p.1 + 1)) p.2 :=
    Computable.comp (f := fun x : (Q3 × Q3) × (Q3 × Q3) × Q3 => qlin x.1 x.2.1 x.2.2)
      (g := fun p : ℕ × Q3 => (nd p.1, nd (p.1 + 1), p.2)) primrec_qlin.to_comp h3
  exact Computable.cond h5 (Computable.const z) h4

lemma comp_inseg (nd : ℕ → Q3 × Q3) (hn : Computable nd) (w : Q3) :
    Computable fun p : ℕ × Q3 => qleb p.2 w ||
      (qleb (nd p.1).1 p.2 && qleb p.2 (nd (p.1 + 1)).1) :=
  Primrec.or.to_comp.comp (primrec_qleb.to_comp.comp Computable.snd
    (Computable.const w)) (Primrec.and.to_comp.comp
      (primrec_qleb.to_comp.comp (Computable.fst.comp (hn.comp Computable.fst)) Computable.snd)
      (primrec_qleb.to_comp.comp Computable.snd
        (Computable.fst.comp (hn.comp (Computable.succ.comp Computable.fst)))))

lemma comp_ent (gv : ℕ → Q3 → Q3) (ins : ℕ → Q3 → Bool) (hg : Computable₂ gv)
    (hi : Computable₂ ins) : Computable fun x : ℕ × Q3 × ℕ × Q3 × ℕ =>
      bif decide (qlt x.2.1 (x.2.2).2.1) && ins x.1 x.2.1 && ins x.2.2.1 (x.2.2).2.1
      then some ((toCode x.2.1, toCode (x.2.2).2.1),
        (toCode (qadd (gv x.1 x.2.1) (qneg (epsQ (x.2.2).2.2))),
         toCode (qadd (gv x.2.2.1 (x.2.2).2.1) (epsQ (x.2.2).2.2))))
      else none := by
  have p1 : Computable fun x : ℕ × Q3 × ℕ × Q3 × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have p2 : Computable fun x : ℕ × Q3 × ℕ × Q3 × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have p3 : Computable fun x : ℕ × Q3 × ℕ × Q3 × ℕ => (x.2.2).2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have p4 : Computable fun x : ℕ × Q3 × ℕ × Q3 × ℕ => (x.2.2).2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have tc := primrec_toCode.to_comp
  have ep := primrec_epsQ.to_comp.comp p4
  refine Computable.cond ?_ ?_ (Computable.const none)
  · exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
      (primrec_qlt.decide.to_comp.comp p1 p3) (hi.comp Computable.fst p1)) (hi.comp p2 p3)
  · exact Computable.option_some.comp (Computable.pair (Computable.pair (tc.comp p1) (tc.comp p3))
      (Computable.pair (tc.comp (primrec_qadd.to_comp.comp (hg.comp Computable.fst p1)
        (primrec_qneg.to_comp.comp ep)))
        (tc.comp (primrec_qadd.to_comp.comp (hg.comp p2 p3) ep))))

section Approx
variable (c : Nat.Partrec.Code) (b0 : Q3) (f : RationalCode → Part RationalCode) (d k : ℕ) (L : Q3)

noncomputable def gval (i : ℕ) (a : Q3) : Q3 :=
  bif qleb a b0 then (node c b0 f d k L 0).2 else qlin (node c b0 f d k L i) (node c b0 f d k L (i + 1)) a

noncomputable def inseg (i : ℕ) (a : Q3) : Bool :=
  qleb a b0 || (qleb (node c b0 f d k L i).1 a && qleb a (node c b0 f d k L (i + 1)).1)

noncomputable def ent (x : ℕ × Q3 × ℕ × Q3 × ℕ) :
    Option ((RationalCode × RationalCode) × (RationalCode × RationalCode)) :=
  bif decide (qlt x.2.1 (x.2.2).2.1) && inseg c b0 f d k L x.1 x.2.1 && inseg c b0 f d k L x.2.2.1 (x.2.2).2.1
  then some ((toCode x.2.1, toCode (x.2.2).2.1),
    (toCode (qadd (gval c b0 f d k L x.1 x.2.1) (qneg (epsQ (x.2.2).2.2))),
     toCode (qadd (gval c b0 f d k L x.2.2.1 (x.2.2).2.1) (epsQ (x.2.2).2.2))))
  else none

noncomputable def approxF (n : ℕ) :
    Option ((RationalCode × RationalCode) × (RationalCode × RationalCode)) :=
  (Encodable.decode (α := ℕ × Q3 × ℕ × Q3 × ℕ) n).bind (ent c b0 f d k L)

variable {c b0 f d k L} {α β : ℝ} (H : Hyp c b0 f L α β d k)
include H

lemma computable_node : Computable (node c b0 f d k L) :=
  Primrec.list_headI.to_comp.comp (computable_hist c b0 f d k L H.hf (hdom H)
    fun n => valid_exists H (valid_hist H n))

lemma computable_gval : Computable₂ (gval c b0 f d k L) :=
  (comp_gval _ (computable_node H) _ _).of_eq fun _ => rfl

lemma computable_inseg : Computable₂ (inseg c b0 f d k L) :=
  (comp_inseg _ (computable_node H) _).of_eq fun _ => rfl

lemma computable_ent : Computable (ent c b0 f d k L) :=
  (comp_ent _ _ (computable_gval H) (computable_inseg H)).of_eq fun _ => rfl

lemma computable_approxF : Computable (approxF c b0 f d k L) :=
  Computable.option_bind Computable.decode ((computable_ent H).comp Computable.snd)

lemma gval_spec {i : ℕ} {a : Q3} (h : inseg c b0 f d k L i a = true) :
    qv (gval c b0 f d k L i a) = pl (uu c b0 f d k L) (vv c b0 f d k L) (qv a) ∧ qv a < β := by
  have HP := pldata H
  have hu0 : uu c b0 f d k L 0 = qv b0 := uu_zero
  by_cases ha : qv a ≤ qv b0
  · have hb : qleb a b0 = true := (qleb_iff _ _).2 ha
    simp only [gval, hb, cond_true]
    exact ⟨by rw [pl_low (by rw [hu0]; exact ha)]; rfl, lt_of_le_of_lt ha H.hb0⟩
  · have hb : qleb a b0 = false := by
      rw [Bool.eq_false_iff]; intro h'
      exact ha ((qleb_iff _ _).1 h')
    simp only [inseg, hb, Bool.false_or, Bool.and_eq_true, qleb_iff] at h
    simp only [gval, hb, cond_false]
    have hlt : qv (node c b0 f d k L i).1 < qv (node c b0 f d k L (i + 1)).1 :=
      (uu_strict H) (Nat.lt_succ_self i)
    rw [qv_qlin _ _ _ hlt, pl_eq HP h.1 h.2]
    exact ⟨rfl, lt_of_le_of_lt h.2 ((node_valid H (i + 1)).1)⟩

lemma inseg_exists {a : Q3} (ha : qv a < β) : ∃ i, inseg c b0 f d k L i a = true := by
  by_cases h0 : qv a ≤ qv b0
  · refine ⟨0, ?_⟩
    simp [inseg, (qleb_iff a b0).2 h0]
  · push Not at h0
    obtain ⟨i, h1, h2⟩ := cover (pldata H) (show uu c b0 f d k L 0 ≤ qv a by
      rw [uu_zero]; exact h0.le) ha
    refine ⟨i, ?_⟩
    simp only [inseg, Bool.or_eq_true, Bool.and_eq_true, qleb_iff]
    exact Or.inr ⟨h1, h2.le⟩

lemma approx_sound {n : ℕ} {a b c' e : RationalCode}
    (h : approxF c b0 f d k L n = some ((a, b), (c', e))) (t : ℝ) (ht : t ∈ Set.Iio β)
    (hat : value a < t) (htb : t < value b) :
    value c' < pl (uu c b0 f d k L) (vv c b0 f d k L) t ∧ pl (uu c b0 f d k L) (vv c b0 f d k L) t < value e := by
  have HP := pldata H
  unfold approxF at h
  obtain ⟨x, -, hx⟩ := Option.bind_eq_some_iff.1 h
  unfold ent at hx
  by_cases hb : (decide (qlt x.2.1 (x.2.2).2.1) && inseg c b0 f d k L x.1 x.2.1 &&
      inseg c b0 f d k L x.2.2.1 (x.2.2).2.1) = true
  · rw [hb, cond_true] at hx
    simp only [Option.some.injEq, Prod.mk.injEq] at hx
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hx
    simp only [Bool.and_eq_true] at hb
    obtain ⟨⟨-, h1⟩, h2⟩ := hb
    obtain ⟨g1, -⟩ := gval_spec H h1
    obtain ⟨g2, hb2⟩ := gval_spec H h2
    rw [value_toCode] at hat htb
    simp only [value_toCode, qv_qadd, qv_qneg, qv_epsQ, g1, g2]
    have hpos : 0 < 1 / (((x.2.2).2.2 : ℝ) + 1) := by positivity
    have m1 := pl_mono HP hat.le ht
    have m2 := pl_mono HP htb.le hb2
    constructor <;> linarith
  · rw [Bool.not_eq_true] at hb
    rw [hb, cond_false] at hx
    exact absurd hx (by simp)

lemma approx_complete (t : ℝ) (ht : t ∈ Set.Iio β) (ε : ℝ) (hε : ε > 0) :
    ∃ n a b c' e, approxF c b0 f d k L n = some ((a, b), (c', e)) ∧
      value a < t ∧ t < value b ∧ value e - value c' < ε := by
  have HP := pldata H
  set D : ℝ := ((d : ℝ) * (α - qv L)) ^ (((k + 1 : ℕ) : ℝ)⁻¹)
  set s : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
  have hD : 0 ≤ D := HP.D0
  have hs : 0 < s := HP.s0
  set x0 : ℝ := ε / (2 * (3 * D + 1)) with hx0
  have hx0p : 0 < x0 := by positivity
  set η : ℝ := x0 ^ s⁻¹
  have hη : 0 < η := Real.rpow_pos_of_pos hx0p _
  have hηs : η ^ s = x0 := Real.rpow_inv_rpow hx0p.le hs.ne'
  have hsmall : 3 * D * x0 < ε / 2 := by
    rw [hx0, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨a, ha1, ha2⟩ := exists_q3_btwn (show t - η / 2 < t by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_q3_btwn (show t < min β (t + η / 2) from
    lt_min ht (by linarith))
  have hbβ : qv b < β := lt_of_lt_of_le hb2 (min_le_left _ _)
  have hbη : qv b < t + η / 2 := lt_of_lt_of_le hb2 (min_le_right _ _)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 4 by linarith)
  obtain ⟨i, hi⟩ := inseg_exists H (show qv a < β by linarith [show t < β from ht])
  obtain ⟨j, hj⟩ := inseg_exists H hbβ
  have hab : decide (qlt a b) = true := by
    rw [decide_eq_true_eq, qlt_iff]; linarith
  refine ⟨Encodable.encode (i, a, j, b, m), toCode a, toCode b,
    toCode (qadd (gval c b0 f d k L i a) (qneg (epsQ m))), toCode (qadd (gval c b0 f d k L j b) (epsQ m)),
    ?_, ?_, ?_, ?_⟩
  · simp only [approxF, Encodable.encodek, Option.bind_some, ent, hab, hi, hj, Bool.and_self,
      cond_true]
  · rw [value_toCode]; exact ha2
  · rw [value_toCode]; exact hb1
  · simp only [value_toCode, qv_qadd, qv_qneg, qv_epsQ, (gval_spec H hi).1, (gval_spec H hj).1]
    have h1 := pl_hold HP (show qv a ≤ qv b by linarith) hbβ
    have h2 : (qv b - qv a) ^ s ≤ η ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs.le
    rw [hηs] at h2
    have h3 : 3 * D * (qv b - qv a) ^ s ≤ 3 * D * x0 :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith

lemma computableOn : ComputableOn (pl (uu c b0 f d k L) (vv c b0 f d k L)) (Set.Iio β) :=
  ⟨approxF c b0 f d k L, computable_approxF H, fun _ _ _ _ _ h t ht h1 h2 => approx_sound H h t ht h1 h2,
    fun t ht ε hε => approx_complete H t ht ε hε⟩

end Approx


/-! ## From the interpolant back to a reduction -/

def xpos (w : Q3) (q : RationalCode) : Q3 := bif qleb (ofCode q) w then w else ofCode q

lemma qv_xpos (w : Q3) (q : RationalCode) : qv (xpos w q) = max (value q) (qv w) := by
  unfold xpos
  cases h : qleb (ofCode q) w
  · rw [cond_false, qv_ofCode]
    have : ¬ value q ≤ qv w := by
      intro h'; rw [← qv_ofCode, ← qleb_iff] at h'; rw [h'] at h; exact absurd h (by simp)
    rw [max_eq_left (by linarith)]
  · rw [cond_true]
    rw [qleb_iff, qv_ofCode] at h
    rw [max_eq_right h]

abbrev Ent := (RationalCode × RationalCode) × (RationalCode × RationalCode)

def sc (c : Nat.Partrec.Code) (w : Q3) (a : RationalCode × ℕ × Ent) : Bool :=
  (Nat.Partrec.Code.evaln a.2.1.unpair.1.unpair.2 c a.2.1.unpair.1.unpair.1).isSome &&
  decide (qlt (ofCode a.1) (ofCode (Denumerable.ofNat RationalCode a.2.1.unpair.1.unpair.1))) &&
  decide (qlt (ofCode (a.2.2).1.1) (xpos w a.1)) && decide (qlt (xpos w a.1) (ofCode (a.2.2).1.2)) &&
  decide (qlt (qadd (ofCode (a.2.2).2.2) (qneg (ofCode (a.2.2).2.1))) one3) &&
  decide (qlt (qadd (ofCode (a.2.2).2.2) (qneg (ofCode (a.2.2).2.1)))
    (qadd (ofCode (Denumerable.ofNat RationalCode a.2.1.unpair.1.unpair.1)) (qneg (ofCode a.1))))

lemma primrec_xpos (w : Q3) : Primrec (xpos w) :=
  Primrec.cond (primrec_qleb.comp primrec_ofCode (Primrec.const w)) (Primrec.const w)
    primrec_ofCode

lemma primrec_sc (c : Nat.Partrec.Code) (w : Q3) : Primrec (sc c w) := by
  have pj : Primrec fun a : RationalCode × ℕ × Ent => a.2.1.unpair.1.unpair.1 :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.snd))))
  have ps : Primrec fun a : RationalCode × ℕ × Ent => a.2.1.unpair.1.unpair.2 :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.fst.comp Primrec.snd))))
  have pq' : Primrec fun a : RationalCode × ℕ × Ent =>
      ofCode (Denumerable.ofNat RationalCode a.2.1.unpair.1.unpair.1) :=
    Primrec.comp (f := ofCode) (g := fun a : RationalCode × ℕ × Ent =>
      Denumerable.ofNat RationalCode a.2.1.unpair.1.unpair.1) primrec_ofCode
      (Primrec.comp (f := Denumerable.ofNat RationalCode)
        (g := fun a : RationalCode × ℕ × Ent => a.2.1.unpair.1.unpair.1) (Primrec.ofNat _) pj)
  have pq : Primrec fun a : RationalCode × ℕ × Ent => ofCode a.1 :=
    Primrec.comp (f := ofCode) (g := fun a : RationalCode × ℕ × Ent => a.1) primrec_ofCode
      Primrec.fst
  have pa : Primrec fun a : RationalCode × ℕ × Ent => ofCode (a.2.2).1.1 :=
    Primrec.comp (f := ofCode) (g := fun a : RationalCode × ℕ × Ent => (a.2.2).1.1) primrec_ofCode
      (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have pb : Primrec fun a : RationalCode × ℕ × Ent => ofCode (a.2.2).1.2 :=
    Primrec.comp (f := ofCode) (g := fun a : RationalCode × ℕ × Ent => (a.2.2).1.2) primrec_ofCode
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have pc : Primrec fun a : RationalCode × ℕ × Ent => ofCode (a.2.2).2.1 :=
    Primrec.comp (f := ofCode) (g := fun a : RationalCode × ℕ × Ent => (a.2.2).2.1) primrec_ofCode
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have pe' : Primrec fun a : RationalCode × ℕ × Ent => ofCode (a.2.2).2.2 :=
    Primrec.comp (f := ofCode) (g := fun a : RationalCode × ℕ × Ent => (a.2.2).2.2) primrec_ofCode
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have px : Primrec fun a : RationalCode × ℕ × Ent => xpos w a.1 :=
    Primrec.comp (f := xpos w) (g := fun a : RationalCode × ℕ × Ent => a.1) (primrec_xpos w)
      Primrec.fst
  have pw : Primrec fun a : RationalCode × ℕ × Ent =>
      qadd (ofCode (a.2.2).2.2) (qneg (ofCode (a.2.2).2.1)) :=
    Primrec₂.comp (f := qadd) (g := fun a : RationalCode × ℕ × Ent => ofCode (a.2.2).2.2)
      (h := fun a : RationalCode × ℕ × Ent => qneg (ofCode (a.2.2).2.1)) primrec_qadd pe'
      (Primrec.comp (f := qneg) (g := fun a : RationalCode × ℕ × Ent => ofCode (a.2.2).2.1)
        primrec_qneg pc)
  have pv : Primrec fun a : RationalCode × ℕ × Ent =>
      qadd (ofCode (Denumerable.ofNat RationalCode a.2.1.unpair.1.unpair.1)) (qneg (ofCode a.1)) :=
    Primrec₂.comp (f := qadd)
      (g := fun a : RationalCode × ℕ × Ent => ofCode (Denumerable.ofNat RationalCode a.2.1.unpair.1.unpair.1))
      (h := fun a : RationalCode × ℕ × Ent => qneg (ofCode a.1)) primrec_qadd pq'
      (Primrec.comp (f := qneg) (g := fun a : RationalCode × ℕ × Ent => ofCode a.1) primrec_qneg pq)
  have p0' : Primrec fun a : RationalCode × ℕ × Ent =>
      Nat.Partrec.Code.evaln a.2.1.unpair.1.unpair.2 c a.2.1.unpair.1.unpair.1 :=
    Primrec.comp (f := fun x : (ℕ × Nat.Partrec.Code) × ℕ => Nat.Partrec.Code.evaln x.1.1 x.1.2 x.2)
      (g := fun a : RationalCode × ℕ × Ent =>
        ((a.2.1.unpair.1.unpair.2, c), a.2.1.unpair.1.unpair.1))
      Nat.Partrec.Code.primrec_evaln (Primrec.pair (Primrec.pair ps (Primrec.const c)) pj)
  have p0 : Primrec fun a : RationalCode × ℕ × Ent =>
      (Nat.Partrec.Code.evaln a.2.1.unpair.1.unpair.2 c a.2.1.unpair.1.unpair.1).isSome :=
    Primrec.comp (f := Option.isSome) (g := fun a : RationalCode × ℕ × Ent =>
      Nat.Partrec.Code.evaln a.2.1.unpair.1.unpair.2 c a.2.1.unpair.1.unpair.1)
      Primrec.option_isSome p0'
  have dl : ∀ {u w : RationalCode × ℕ × Ent → Q3}, Primrec u → Primrec w →
      Primrec fun a => decide (qlt (u a) (w a)) := fun hu hw =>
    Primrec₂.comp (f := fun x y => decide (qlt x y)) primrec_qlt.decide hu hw
  have an : ∀ {u w : RationalCode × ℕ × Ent → Bool}, Primrec u → Primrec w →
      Primrec fun a => u a && w a := fun hu hw =>
    Primrec₂.comp (f := and) Primrec.and hu hw
  unfold sc
  exact an (an (an (an (an p0 (dl pq pq')) (dl pa px)) (dl px pb)) (dl pw (Primrec.const one3)))
    (dl pw pv)

def srch (c : Nat.Partrec.Code) (w : Q3) (F : ℕ → Option Ent) (q : RationalCode) (N : ℕ) :
    Option RationalCode :=
  (F N.unpair.2).bind fun x => bif sc c w (q, N, x) then some x.2.1 else none

lemma comp_srch (c : Nat.Partrec.Code) (w : Q3) (F : ℕ → Option Ent) (hF : Computable F) :
    Computable₂ (srch c w F) := by
  have h1 : Computable fun p : RationalCode × ℕ => F p.2.unpair.2 :=
    hF.comp (Computable.snd.comp (Primrec.unpair.to_comp.comp Computable.snd))
  have h2 : Computable₂ fun (p : RationalCode × ℕ) (x : Ent) =>
      bif sc c w (p.1, p.2, x) then some x.2.1 else none := by
    refine Computable.cond ((primrec_sc c w).to_comp.comp ?_) ?_ (Computable.const none)
    · exact Computable.pair (Computable.fst.comp Computable.fst)
        (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
    · exact Computable.option_some.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))
  exact (Computable.option_bind h1 h2).of_eq fun p => rfl

section Back
variable {α β : ℝ} {c : Nat.Partrec.Code} {g : ℝ → ℝ} {F : ℕ → Option Ent} {Hc ξ : ℝ}
  {D : Set ℝ} {w : Q3}
  (hwβ : qv w < β) (hwD : Set.Ico (qv w) β ⊆ D)
  (hc : ∀ q : RationalCode, value q < β ↔
    ∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode q)).isSome)
  (hgα : ∀ t ∈ D, g t < α) (hmono : MonotoneOn g D)
  (hsound : ∀ n a b c' e, F n = some ((a, b), (c', e)) → ∀ t ∈ D, value a < t →
    t < value b → value c' < g t ∧ g t < value e)
  (hcomp : ∀ t ∈ D, ∀ ε > 0, ∃ n a b c' e, F n = some ((a, b), (c', e)) ∧
    value a < t ∧ t < value b ∧ value e - value c' < ε)
  (hlim : Tendsto g (𝓝[D] β) (𝓝 α))
  (hH : 0 < Hc) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
  (hhold : ∀ s ∈ D, ∀ t ∈ D, |g s - g t| ≤ Hc * |s - t| ^ ξ)

include hwβ hwD hlim hhold hξ0 in
lemma gap_bound {t : ℝ} (ht : t ∈ D) (htβ : t < β) : α - g t ≤ Hc * (β - t) ^ ξ := by
  have h0 : (𝓝[Set.Ico (qv w) β] β).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_Ico hwβ.ne]; exact ⟨hwβ.le, le_rfl⟩)
  have : (𝓝[D] β).NeBot := h0.mono (nhdsWithin_mono β hwD)
  have h1 : Tendsto (fun s => g s - g t) (𝓝[D] β) (𝓝 (α - g t)) := hlim.sub_const _
  have hc' : ContinuousAt (fun s : ℝ => Hc * |s - t| ^ ξ) β :=
    continuousAt_const.mul ((Real.continuousAt_rpow_const _ _ (Or.inr hξ0.le)).comp
      (continuous_abs.comp (continuous_id.sub continuous_const)).continuousAt)
  have h2 : Tendsto (fun s : ℝ => Hc * |s - t| ^ ξ) (𝓝[D] β) (𝓝 (Hc * |β - t| ^ ξ)) :=
    hc'.tendsto.mono_left nhdsWithin_le_nhds
  have h3 : ∀ᶠ s in 𝓝[D] β, g s - g t ≤ Hc * |s - t| ^ ξ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (le_abs_self _).trans (hhold s hs t ht)
  have := le_of_tendsto_of_tendsto h1 h2 h3
  rwa [abs_of_nonneg (by linarith)] at this

include hwβ hwD hc hgα hmono hsound hcomp hlim hH hξ0 hξ1 hhold in
lemma back : ∃ d k : ℕ, ∃ f : RationalCode → Part RationalCode, 0 < d ∧ 0 < k ∧
    (∀ q, value q < β → ∃ r ∈ f q, value r < α ∧ (α - value r) ^ k < d * (β - value q)) ∧
    (Computable F → Partrec f) := by
  have hwD' : qv w ∈ D := hwD ⟨le_rfl, hwβ⟩
  set A : ℝ := α - g (qv w) with hA
  have hA0 : 0 < A := by rw [hA]; linarith [hgα _ hwD']
  set k : ℕ := ⌈ξ⁻¹⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (by
    rw [hk]; exact (Nat.ceil_pos.2 (inv_pos.2 hξ0)).ne')
  have hkξ : 1 ≤ ξ * k := by
    have := Nat.le_ceil ξ⁻¹
    rw [← hk] at this
    calc (1 : ℝ) = ξ * ξ⁻¹ := (mul_inv_cancel₀ hξ0.ne').symm
      _ ≤ ξ * k := mul_le_mul_of_nonneg_left this hξ0.le
  set d : ℕ := ⌈max ((Hc + 1) ^ k) ((A + 1) ^ k)⌉₊ + 1 with hd
  have hd1 : (Hc + 1) ^ k < d := by
    rw [hd]; push_cast
    linarith [Nat.le_ceil (max ((Hc + 1) ^ k) ((A + 1) ^ k)),
      le_max_left ((Hc + 1) ^ k) ((A + 1) ^ k)]
  have hd2 : (A + 1) ^ k < d := by
    rw [hd]; push_cast
    linarith [Nat.le_ceil (max ((Hc + 1) ^ k) ((A + 1) ^ k)),
      le_max_right ((Hc + 1) ^ k) ((A + 1) ^ k)]
  refine ⟨d, k, fun q => Nat.rfindOpt (srch c w F q), by omega, hk1, fun q hq => ?_,
    fun hF => Partrec.rfindOpt (comp_srch c w F hF)⟩
  have htD : ∀ q : RationalCode, value q < β → max (value q) (qv w) ∈ D ∧
      max (value q) (qv w) < β := fun q hq =>
    ⟨hwD ⟨le_max_right _ _, max_lt hq hwβ⟩, max_lt hq hwβ⟩
  -- the search succeeds
  have hdom : (Nat.rfindOpt (srch c w F q)).Dom := by
    obtain ⟨q', h1, h2⟩ := exists_code_btwn hq
    obtain ⟨s, hs⟩ := (hc q').1 h2
    obtain ⟨n, a, b, c', e, hF, ha, hb, he⟩ := hcomp _ (htD q hq).1 (min 1 (value q' - value q))
      (lt_min one_pos (by linarith))
    refine Nat.rfindOpt_dom.2 ⟨Nat.pair (Nat.pair (Encodable.encode q') s) n, c', ?_⟩
    have hsc : sc c w (q, Nat.pair (Nat.pair (Encodable.encode q') s) n, ((a, b), (c', e))) =
        true := by
      simp only [sc, Nat.unpair_pair, Denumerable.ofNat_encode, Bool.and_eq_true,
        decide_eq_true_eq, qlt_iff, qv_ofCode, qv_xpos, qv_qadd, qv_qneg, qv_one3]
      refine ⟨⟨⟨⟨⟨hs, h1⟩, ha⟩, hb⟩, ?_⟩, ?_⟩
      · linarith [min_le_left 1 (value q' - value q)]
      · linarith [min_le_right 1 (value q' - value q)]
    simp only [srch, Nat.unpair_pair, hF, Option.bind_some, hsc, cond_true]
    rfl
  refine ⟨_, Part.get_mem hdom, ?_⟩
  obtain ⟨N, hN⟩ := Nat.rfindOpt_spec (Part.get_mem hdom)
  set r := (Nat.rfindOpt (srch c w F q)).get hdom
  simp only [srch] at hN
  obtain ⟨⟨⟨a, b⟩, ⟨c', e⟩⟩, hFN, hx⟩ := Option.bind_eq_some_iff.1 hN
  cases hb : sc c w (q, N, ((a, b), (c', e)))
  · rw [hb, cond_false] at hx; exact absurd hx (by simp)
  rw [hb, cond_true, Option.some.injEq] at hx
  simp only at hx
  rw [← hx]
  simp only [sc, Bool.and_eq_true, decide_eq_true_eq, qlt_iff, qv_ofCode, qv_xpos, qv_qadd,
    qv_qneg, qv_one3] at hb
  obtain ⟨⟨⟨⟨⟨hs, hqq⟩, ha⟩, hbb⟩, he1⟩, he2⟩ := hb
  set q' := Denumerable.ofNat RationalCode N.unpair.1.unpair.1
  have hq'β : value q' < β := by
    rw [hc, Denumerable.encode_ofNat]; exact ⟨_, hs⟩
  set t := max (value q) (qv w)
  obtain ⟨htD', htβ⟩ := htD q hq
  obtain ⟨hr1, hr2⟩ := hsound _ _ _ _ _ hFN t htD' ha hbb
  have hgt : g (qv w) ≤ g t := hmono hwD' htD' (le_max_right _ _)
  have hgα' := hgα t htD'
  have hgap := gap_bound hwβ hwD hlim hξ0 hhold htD' htβ
  have hpos : 0 < α - value c' := by linarith
  set u := β - value q with hu
  have hu0 : 0 < u := by linarith
  have hβt : β - t ≤ u := by rw [hu]; linarith [le_max_left (value q) (qv w)]
  refine ⟨by linarith, ?_⟩
  have hmono' : (β - t) ^ ξ ≤ u ^ ξ := Real.rpow_le_rpow (by linarith) hβt hξ0.le
  rcases le_or_gt u 1 with hu1 | hu1
  · have hu' : u ≤ u ^ ξ := by
      have := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hξ1
      rwa [Real.rpow_one] at this
    have hbound : α - value c' < (Hc + 1) * u ^ ξ := by
      have : value e - value c' < u := by linarith
      nlinarith
    have hpow : (α - value c') ^ k < ((Hc + 1) * u ^ ξ) ^ k :=
      pow_lt_pow_left₀ hbound hpos.le (by omega)
    have hk' : (u ^ ξ) ^ k ≤ u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      have := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hkξ
      rwa [Real.rpow_one] at this
    calc (α - value c') ^ k < ((Hc + 1) * u ^ ξ) ^ k := hpow
      _ = (Hc + 1) ^ k * (u ^ ξ) ^ k := mul_pow _ _ _
      _ ≤ (Hc + 1) ^ k * u := mul_le_mul_of_nonneg_left hk' (by positivity)
      _ ≤ d * u := mul_le_mul_of_nonneg_right hd1.le hu0.le
  · have hlt : α - value c' < A + 1 := by rw [hA]; linarith
    calc (α - value c') ^ k < (A + 1) ^ k := pow_lt_pow_left₀ hlt hpos.le (by omega)
      _ < d := hd2
      _ = d * 1 := (mul_one _).symm
      _ < d * u := mul_lt_mul_of_pos_left hu1 (by positivity)

end Back

/-! ## Assembly -/

lemma computableOn_mono {g : ℝ → ℝ} {D E : Set ℝ} (h : ComputableOn g D) (hED : E ⊆ D) :
    ComputableOn g E := by
  obtain ⟨F, hF, hs, hc⟩ := h
  exact ⟨F, hF, fun n a b c e hn t ht => hs n a b c e hn t (hED ht), fun t ht => hc t (hED ht)⟩

lemma forward {α β : ℝ} {c : Nat.Partrec.Code} {b0 L : Q3}
    (hc : ∀ q : RationalCode, value q < β ↔
      ∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode q)).isSome)
    (hb0 : qv b0 < β) (hL : qv L < α) (hqs : QuasiSolovay α β) :
    ∃ g : ℝ → ℝ, (∀ t < β, qv L ≤ g t ∧ g t < α) ∧ MonotoneOn g (Set.Iio β) ∧
      ComputableOn g (Set.Iio β) ∧ Tendsto g (𝓝[Set.Iio β] β) (𝓝 α) ∧
      ∃ H ξ : ℝ, 0 < H ∧ 0 < ξ ∧ ξ < 1 ∧
        ∀ s ∈ Set.Iio β, ∀ t ∈ Set.Iio β, |g s - g t| ≤ H * |s - t| ^ ξ := by
  obtain ⟨d, k, f, hd, hk, hf, hq⟩ := hqs
  have H : Hyp c b0 f L α β d k := ⟨hc, hb0, hL, hk, hd, hq, hf⟩
  have HP := pldata H
  refine ⟨pl (uu c b0 f d k L) (vv c b0 f d k L), fun t ht => ⟨?_, ?_⟩,
    fun x _ y hy hxy => pl_mono HP hxy hy, computableOn H, ?_, ?_⟩
  · exact (vv_zero H).trans (pl_ge HP ht)
  · exact pl_lt HP (fun i => (node_valid H i).2.1) ht
  · exact pl_tendsto HP (fun i => (node_valid H i).2.1) (vv_tendsto H)
  · refine ⟨3 * ((d : ℝ) * (α - qv L)) ^ (((k + 1 : ℕ) : ℝ)⁻¹), ((k + 1 : ℕ) : ℝ)⁻¹, ?_, HP.s0,
      s_lt_one H, fun s hs t ht => pl_abs HP hs ht⟩
    have := D_pos H
    positivity

lemma sol : type_of% @OMA.S_arxiv_1903_08625_c2.main := by
  intro α β _ hβL
  obtain ⟨fβ, hfβ, hdomβ⟩ := hβL
  obtain ⟨c, hc'⟩ := dom_evaln hfβ
  have hc : ∀ q : RationalCode, value q < β ↔
      ∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode q)).isSome :=
    fun q => (hdomβ q).symm.trans (hc' q)
  refine ⟨⟨fun hqs => ?_, fun ⟨g, hgα, hmono, ⟨F, hF, hsound, hcomp⟩, hlim, ⟨Hc, ξ, hH, hξ0, hξ1, hhold⟩⟩ => ?_⟩,
    fun hα hβ => ⟨fun hqs => ?_, fun ⟨g, hgD, hmono, ⟨F, hF, hsound, hcomp⟩, hlim, ⟨Hc, ξ, hH, hξ0, hξ1, hhold⟩⟩ => ?_⟩⟩
  · obtain ⟨b0, -, hb0⟩ := exists_q3_btwn (show β - 1 < β by linarith)
    obtain ⟨L, -, hL⟩ := exists_q3_btwn (show α - 1 < α by linarith)
    obtain ⟨g, hg1, hg2, hg3, hg4, hg5⟩ := forward hc hb0 hL hqs
    exact ⟨g, fun t ht => (hg1 t ht).2, hg2, hg3, hg4, hg5⟩
  · obtain ⟨w, -, hw⟩ := exists_q3_btwn (show β - 1 < β by linarith)
    obtain ⟨d, k, f, hd, hk, hq, hpf⟩ := back (D := Set.Iio β) hw
      (fun t ht => ht.2) hc hgα hmono hsound hcomp hlim hH hξ0 hξ1.le hhold
    exact ⟨d, k, f, hd, hk, hpf hF, hq⟩
  · obtain ⟨g, hg1, hg2, hg3, hg4, H, ξ, hH, hξ0, hξ1, hhold⟩ :=
      forward hc (show qv zero3 < β by rw [qv_zero3]; exact hβ)
        (show qv zero3 < α by rw [qv_zero3]; exact hα) hqs
    refine ⟨g, fun t ht => ⟨?_, (hg1 t ht.2).2⟩, hg2.mono Set.Ico_subset_Iio_self,
      computableOn_mono hg3 Set.Ico_subset_Iio_self,
      hg4.mono_left (nhdsWithin_mono _ Set.Ico_subset_Iio_self),
      ⟨H, ξ, hH, hξ0, hξ1.le, fun s hs t ht => hhold s hs.2 t ht.2⟩⟩
    have := (hg1 t ht.2).1
    rwa [qv_zero3] at this
  · obtain ⟨d, k, f, hd, hk, hq, hpf⟩ := back (D := Set.Ico 0 β) (w := zero3)
      (by rw [qv_zero3]; exact hβ) (by rw [qv_zero3]) hc
      (fun t ht => (hgD t ht).2) hmono hsound hcomp hlim hH hξ0 hξ1 hhold
    exact ⟨d, k, f, hd, hk, hpf hF, hq⟩

end OMA.P_arxiv_1903_08625_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625_c2.main :=
  OMA.P_arxiv_1903_08625_c2.sol

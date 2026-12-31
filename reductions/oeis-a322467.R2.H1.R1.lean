import OMAReductions.R_oeis_a322467_R2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A322467

/-!
Free digit positions and the total length of the repeated-block sequence.
I use the finite-prefix construction in the parent reduction by @huynd2210.
A bound on total written length holds without either hypothesis.
The remaining tests concern densely prescribed windows only.
-/
namespace OMA.R_oeis_a322467_R2_H1_R1
open OMA.S_oeis_a322467 OMA.R_oeis_a322467_R2 Finset

lemma monot (a : ℕ → ℕ) : Monotone (startOf a) :=
  monotone_nat_of_le_succ (by intro k;rw [start_succ];omega)

lemma min_word (a : ℕ → ℕ) (ha : Allowed a)
    (lex : ∀ b, Allowed b → a = b ∨ Earlier a b)
    (n m : ℕ) (hm : 0 < m) (new : ∀ i < n, a i ≠ m)
    (u : ℕ → ℕ) (hu : ∀ t, u t < 10)
    (wb : u (startOf a n + (digits m).length) ≠ 0)
    (sp : ∀ j : Fin (digits m).length, u (startOf a n + j.val) = (digits m).get j)
    (ok : ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j)
    (gap : ∀ i < n, ∀ j : Fin (digits (a i)).length,
      let r := startOf a (i+1) + a i - 1 + j.val
      r < startOf a n + (digits m).length + m - 1 ∨
      startOf a n + (digits m).length + m - 1 + (digits m).length ≤ r ∨
      ∃ l : Fin (digits m).length,
        r = startOf a n + (digits m).length + m - 1 + l.val ∧
        (digits m).get l = (digits (a i)).get j) :
    a n ≤ m := by
  let P := fun (a : ℕ → ℕ) (n : ℕ) =>
    (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
    ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j
  obtain ⟨z,hz,lz,low⟩ := build P rfl
  have ze : z = a := by
    rcases lz a ha with e|⟨i,hi,lt⟩
    · exact e
    rcases lex z hz with e|⟨j,hj,ll⟩
    · exact e.symm
    rcases lt_trichotomy i j with h|rfl|h
    · exact (lt.ne' (hj _ h)).elim
    · omega
    · exact (ll.ne' (hi _ h)).elim
  subst z
  let b := Function.update a n m
  have old : ∀ i < n, b i = a i := fun i hi => Function.update_of_ne hi.ne _ _
  have bn : b n = m := Function.update_self _ _ _
  suffices P b (n+1) from (low n b old this).trans bn.le
  let t := startOf a n + (digits m).length + m - 1
  let v : ℕ → ℕ := fun k => if h : t ≤ k ∧ k-t < (digits m).length
    then (digits m)[k-t]'h.2 else u k
  have keep (k : ℕ) (h : k < t ∨ t + (digits m).length ≤ k) : v k = u k := by
    dsimp [v]
    rw [dif_neg (by omega)]
  have e : startOf b (n+1) = startOf a n + (digits m).length := by
    rw [start_succ, start_eq old le_rfl,bn]
  refine ⟨?_,?_,v,?_,?_,?_⟩
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [old i hi];exact ha.2.1 _
    · omega
  · intro i hi j hj hij
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl <;>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · exact ha.1 (by rw [←old i hi,←old j hj,hij])
    · exact (new i hi (by rw [←old i hi,hij,bn])).elim
    · exact (new j hj (by rw [←old j hj,←hij,bn])).elim
    · rfl
  · intro k
    dsimp [v];split_ifs with h
    · exact small m ⟨_,h.2⟩
    · exact hu k
  · rw [e]
    by_cases eq : startOf a n + (digits m).length = t
    · rw [eq]
      have lead : v t = (digits m).get ⟨0,width hm⟩ := by
        dsimp [v]
        rw [dif_pos (by simpa using width hm)]
        simp
      exact lead.trans_ne (leading hm)
    · rw [keep _ (.inl (by dsimp [t] at *;omega))]
      exact wb
  · intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
    · rw [old i hi,start_eq old hi.le,start_eq old hi]
      intro j
      have h := monot a (show i+1 ≤ n from hi)
      rw [start_succ] at h
      have := j.isLt
      rw [keep _ (.inl (by dsimp [t];omega))]
      refine ⟨(ok i hi j).1,?_⟩
      rcases gap i hi j with h|h|⟨l,hl,he⟩
      · rw [keep _ (.inl h)];exact (ok i hi j).2
      · rw [keep _ (.inr h)];exact (ok i hi j).2
      · rw [hl,←he]
        change v (t+l.val) = _
        have := l.isLt
        dsimp [v]
        rw [dif_pos (by omega)]
        simp
    · rw [bn,e,start_eq old le_rfl]
      intro j
      have := j.isLt
      rw [keep _ (.inl (by dsimp [t];omega))]
      refine ⟨sp j,?_⟩
      change v (t+j.val) = _
      dsimp [v]
      rw [dif_pos (by omega)]
      simp

/-- A previous word forbids its own value and at most its length
plus the new width minus one positions for the duplicate. -/
lemma blocked (a : ℕ → ℕ) (n k : ℕ) :
    ∃ B : Finset ℕ, 0 ∈ B ∧ B.card ≤ 1 + startOf a n + n*(k+1) ∧
      ∀ m ∉ B, (∀ i < n, a i ≠ m) ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        let r := startOf a (i+1)+a i-1+j.val
        r < startOf a n+k+m-1 ∨ startOf a n+k+m-1+k ≤ r := by
  let R := fun i => startOf a (i+1)+a i-1
  let S := fun i => insert (a i) (Ico (R i+2-(startOf a n+2*k))
    (R i+(digits (a i)).length+1-(startOf a n+k)))
  refine ⟨insert 0 ((range n).biUnion S),mem_insert_self _ _,?_,?_⟩
  · have h (i : ℕ) : (S i).card ≤ (digits (a i)).length + (k+1) := by
      unfold S
      apply (card_insert_le _ _).trans
      rw [Nat.card_Ico]
      omega
    have t := (card_biUnion_le (s:=range n) (t:=S)).trans (sum_le_sum fun i _ => h i)
    rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at t
    change _ ≤ startOf a n + n*(k+1) at t
    exact (card_insert_le _ _).trans (by omega)
  · intro m hm
    have ex (i : ℕ) (hi : i < n) : m ∉ S i := fun h =>
      hm (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_range.mpr hi,h⟩))
    constructor
    · intro i hi e
      exact ex i hi (mem_insert.mpr (.inl e.symm))
    intro i hi j
    have z := ex i hi
    simp only [S,mem_insert,mem_Ico,R] at z
    have := j.isLt
    dsimp
    omega

/-- Cutting just before an unforced digit makes the next boundary
feasible. Vary all other unforced non-leading digits independently. -/
lemma pack (a : ℕ → ℕ) (ha : Allowed a)
    (lex : ∀ b, Allowed b → a = b ∨ Earlier a b)
    (n k : ℕ) (hk : 2 ≤ k) (lt : k < (digits (a n)).length)
    (A : Finset ℕ) (sub : A ⊆ Ico 1 k)
    (fr : ∀ i < n, ∀ j : Fin (digits (a i)).length, ∀ z ∈ insert k A,
      startOf a (i+1)+a i-1+j.val ≠ startOf a n+z) :
    10^A.card ≤ 1 + startOf a n + n*(k+1) := by
  let P := fun (a : ℕ → ℕ) (n : ℕ) =>
    (∀ i < n, 0 < a i) ∧ (∀ i < n, ∀ j < n, a i = a j → i = j) ∧
    ∃ u : ℕ → ℕ, (∀ t, u t < 10) ∧ u (startOf a n) ≠ 0 ∧
      ∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i + j.val) = (digits (a i)).get j ∧
        u (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j
  have prev := (OMA.R_oeis_a322467_R2.equiv P rfl a).mp ha n
  obtain ⟨_,_,u,hu,h0,ok⟩ := prev
  let s := startOf a n
  obtain ⟨B,_,size,bad⟩ := blocked a n k
  have words : ∀ f : A → Fin 10, ∃ m : ℕ, m ∈ B ∧
      ∀ z : A, (digits m).getD z.val 10 = (f z).val := by
    intro f
    let w := fun t : ℕ => if t = s+k then 1 else
      if h : t-s ∈ A then (f ⟨t-s,h⟩).val else u t
    have bound (t : ℕ) : w t < 10 := by
      dsimp [w]
      split_ifs
      · decide
      · exact Fin.isLt _
      · exact hu _
    have keep (t : ℕ) (h : ∀ z ∈ insert k A, t ≠ s+z) : w t = u t := by
      have hn : t-s ∉ A := by
        intro hl
        have := (mem_Ico.mp (sub hl)).1
        exact h _ (mem_insert_of_mem hl) (by omega)
      simp only [w,if_neg (h k (mem_insert_self _ _)),dif_neg hn]
    have before (t : ℕ) (h : t ≤ s) : w t = u t := by
      apply keep
      intro z hz
      rcases mem_insert.mp hz with rfl|h'
      · omega
      · have := (mem_Ico.mp (sub h')).1
        omega
    obtain ⟨m,hm,dm,readback⟩ := long_word w bound s k hk (by rw [before s le_rfl];exact h0)
    refine ⟨m,?_,?_⟩
    · by_contra clear
      obtain ⟨new,gap⟩ := bad _ clear
      have wb : w (s+(digits m).length) ≠ 0 := by simp [w,dm]
      have ow : ∀ i < n, ∀ j : Fin (digits (a i)).length,
          w (startOf a i + j.val) = (digits (a i)).get j ∧
          w (startOf a (i+1) + a i - 1 + j.val) = (digits (a i)).get j := by
        intro i hi j
        have h : startOf a (i+1) ≤ s := monot a hi
        rw [start_succ] at h
        have := j.isLt
        rw [before _ (by omega),keep _ (fr i hi j)]
        exact ok i hi j
      have le := min_word a ha lex n m (by omega) new w bound wb readback ow (by
        intro i hi j
        exact (gap i hi j).imp (by rw [dm];exact id)
          (fun h => .inl (by rw [dm];exact h)))
      have lh := Nat.le_length_digits_le 10 _ _ le
      simp only [digits,List.length_reverse] at lt dm
      omega
    · intro z
      obtain ⟨l,h⟩ := mem_Ico.mp (sub z.property)
      have hz : z.val < (digits m).length := by omega
      have e := readback ⟨z.val,hz⟩
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hz]
      change (digits m).get ⟨z.val,hz⟩ = _
      rw [← e]
      simp [w,h.ne,z.property]
  choose g hg using words
  let G := fun f => (⟨g f,(hg f).1⟩ : B)
  have ig : Function.Injective G := by
    intro f h e
    have eg : g f = g h := congrArg Subtype.val e
    funext z
    apply Fin.ext
    rw [← (hg f).2 z, ← (hg h).2 z, eg]
  have h := Fintype.card_le_of_injective G ig
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at h
  exact h.trans size

lemma free_digits (a : ℕ → ℕ) (ha : Allowed a)
    (lex : ∀ b, Allowed b → a = b ∨ Earlier a b)
    (n w b : ℕ) (hw : w ≤ (digits (a n)).length) (hb : 0 < b)
    (cost : 1 + startOf a n + n*w < 10^b) (U : Finset ℕ) (su : U ⊆ Ico 1 w)
    (fr : ∀ i < n, ∀ j : Fin (digits (a i)).length, ∀ z ∈ U,
      startOf a (i+1)+a i-1+j.val ≠ startOf a n+z) :
    U.card ≤ b := by
  by_contra! h
  have ne : U.Nonempty := card_pos.mp (by omega)
  let k := U.max' ne
  have hk : k ∈ U := max'_mem _ _
  have uk := mem_Ico.mp (su hk)
  have A : U.erase k ⊆ Ico 1 k := by
    intro z hz
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    exact mem_Ico.mpr ⟨(mem_Ico.mp (su hz)).1, lt_of_le_of_ne (le_max' _ _ hz) hn⟩
  have size := card_erase_of_mem hk
  have h2 : 2 ≤ k := by
    have := card_le_card A
    rw [Nat.card_Ico] at this
    omega
  have cover : insert k (U.erase k) = U := insert_erase hk
  have l := pack a ha lex n k h2 (by omega) (U.erase k) A (by rw [cover];exact fr)
  have p := Nat.pow_le_pow_right (by decide : 0 < 10) (show b ≤ (U.erase k).card by omega)
  have := Nat.mul_le_mul_left n (show k+1 ≤ w by omega)
  omega

lemma length_step (P : Finset ℕ) (s w b : ℕ)
    (free : ((Ico 1 w).filter (fun z => s+z ∉ P)).card ≤ b) :
    w + (P.filter (· < s)).card ≤ b+1 + (P.filter (· < s+w)).card := by
  let T := (Ico 1 w).filter (fun z => s+z ∈ P)
  have plus : (Ico 1 w).card = T.card + ((Ico 1 w).filter (fun z => s+z ∉ P)).card :=
    (card_filter_add_card_filter_not (s:=Ico 1 w) (fun z => s+z ∈ P)).symm
  rw [Nat.card_Ico] at plus
  have le : T.card ≤ ((P.filter (· < s+w)) \ (P.filter (· < s))).card := by
    apply card_le_card_of_injOn (fun z => s+z)
    · intro z hz
      obtain ⟨hi,hp⟩ := mem_filter.mp hz
      rw [mem_Ico] at hi
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,show s+z < s+w by omega⟩,fun h =>
        (show ¬s+z < s by omega) (mem_filter.mp h).2⟩
    · exact (add_right_injective s).injOn
  rw [card_sdiff_of_subset (by intro i hi;obtain ⟨hi,h⟩ := mem_filter.mp hi;exact mem_filter.mpr ⟨hi,by omega⟩)] at le
  have mono : (P.filter (· < s)).card ≤ (P.filter (· < s+w)).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by omega⟩
  omega

/-- Among the H digits already written, every prescribed one came
from a value at most H. Its source has at most L digits. -/
lemma aggregate (a : ℕ → ℕ) (ha : Allowed a)
    (lex : ∀ b, Allowed b → a = b ∨ Earlier a b) (N : ℕ) :
    startOf a N ≤ N * (3 * (digits (startOf a N)).length + 1) := by
  let H := startOf a N
  let L := (digits H).length
  have base : H < 10^L := by
    simp only [L,digits,List.length_reverse]
    exact Nat.lt_base_pow_length_digits (by decide)
  have nle (i : ℕ) : i ≤ startOf a i := by
    induction i with
    | zero => omega
    | succ i ih => rw [start_succ];have := width (ha.2.1 i);omega
  let R := fun i => startOf a (i+1)+a i-1
  let P := (range N).biUnion (fun i => Ico (R i) (R i + L))
  have count : P.card ≤ N*L := by
    unfold P
    apply card_biUnion_le.trans
    simp [Nat.card_Ico]
  have acc : ∀ n ≤ N, startOf a n ≤ n*(2*L+1) + (P.filter (· < startOf a n)).card := by
    intro n
    induction n with
    | zero => simp [startOf]
    | succ n ih =>
      intro hn
      specialize ih (by omega)
      let s := startOf a n
      let w := (digits (a n)).length
      have edge : s+w ≤ H := by
        have := monot a hn
        rwa [start_succ] at this
      have wp : 0 < w := width (ha.2.1 n)
      have lp : 0 < L := width (by omega : 0 < H)
      have charge : 1 + startOf a n + n*w < 10^(2*L) := by
        have aux : n ≤ s := nle _
        change 1+s+n*w < _
        rw [mul_comm 2 L,pow_mul]
        nlinarith [Nat.mul_le_mul (show n ≤ H by omega) (show w ≤ H by omega),
          Nat.pow_le_pow_left (show H+1 ≤ 10^L by omega) 2]
      have free : ((Ico 1 w).filter (fun z => s+z ∉ P)).card ≤ 2*L := by
        apply free_digits a ha lex n w _ le_rfl (by omega) charge _ (filter_subset _ _)
        intro i hi j z hz eq
        obtain ⟨hb,out⟩ := mem_filter.mp hz
        rw [mem_Ico] at hb
        change R i + j.val = s+z at eq
        have sm : a i ≤ H := by dsimp [R] at eq;omega
        have hlen : (digits (a i)).length ≤ L := by
          simp only [L,digits,List.length_reverse]
          exact Nat.le_length_digits_le _ _ _ sm
        have hj := j.isLt
        exact out (mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),mem_Ico.mpr ⟨by omega,by omega⟩⟩)
      have h := length_step P s w _ free
      rw [start_succ,Nat.succ_mul]
      change s+w ≤ _ + (P.filter (· < s+w)).card
      change s ≤ n*(2*L+1) + (P.filter (· < s)).card at ih
      omega
  have bound := (acc N le_rfl).trans (Nat.add_le_add_left
    ((card_filter_le _ _).trans count) _)
  change H ≤ N*(3*L+1)
  exact bound.trans (le_of_eq (by ring))

lemma exp_bound (u : ℕ) (hu : 2 ≤ u) : 6*u+1 < 10^u := by
  induction u,hu using Nat.le_induction with
  | base => decide
  | succ u hu ih => rw [pow_succ];omega

/-- In particular there are O(N log N) written digits, unconditionally. -/
lemma total (a : ℕ → ℕ) (ha : Allowed a)
    (lex : ∀ b, Allowed b → a = b ∨ Earlier a b) (N : ℕ) (hn : 1 ≤ N) :
    startOf a N ≤ N * (6 * (digits N).length + 4) := by
  let H := startOf a N
  let L := (digits H).length
  let d := (digits N).length
  have dpos : 1 ≤ d := width hn
  have nlt : N < 10^d := by
    simp only [d,digits,List.length_reverse]
    exact Nat.lt_base_pow_length_digits (by decide)
  have b : H ≤ N*(3*L+1) := aggregate a ha lex N
  have bl : L ≤ 2*d+1 := by
    by_contra! h
    let u := L-d-1
    have hu : 2 ≤ u := by dsimp [u];omega
    have lu : L ≤ 2*u := by dsimp [u];omega
    have bu := exp_bound u hu
    have hh : H < 10^(d+u) := by
      rw [pow_add]
      apply b.trans_lt
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right nlt (show 0 < 3*L+1 by omega))
      exact Nat.mul_le_mul_left _ (by omega)
    have ll : L ≤ d+u := by
      simp only [L,digits,List.length_reverse]
      exact (Nat.digits_length_le_iff (by decide : 1 < 10) H).2 hh
    dsimp [u] at ll
    omega
  exact b.trans (Nat.mul_le_mul_left N (show 3*L+1 ≤ 6*d+4 by omega))

/-- A longer term needs almost two thirds of the next 3d positions
to have already been prescribed. We ignore the leading digit. -/
lemma crowded (a : ℕ → ℕ) (ha : Allowed a)
    (lex : ∀ b, Allowed b → a = b ∨ Earlier a b) (N n : ℕ) (hn : n < N)
    (d : ℕ) (hd : d = (digits N).length) (long : 3*d < (digits (a n)).length)
    (U : Finset ℕ) (sub : U ⊆ Icc 1 (3*d))
    (fr : ∀ i < n, ∀ j : Fin (digits (a i)).length, ∀ z ∈ U,
      startOf a (i+1)+a i-1+j.val ≠ startOf a n+z) :
    U.card ≤ d + (digits (9*d+6)).length := by
  have dp : 0 < d := hd.symm ▸ width (show 0 < N by omega)
  apply free_digits a ha lex n (3*d+1) _ long (by omega) _ U _ fr
  · have b := (monot a hn.le).trans (total a ha lex N (by omega))
    rw [←hd] at b
    have c := Nat.mul_le_mul_right (3*d+1) hn.le
    have smallN : N < 10^d := by
      rw [hd,digits,List.length_reverse]
      exact Nat.lt_base_pow_length_digits (by decide)
    have smallD : 9*d+6 < 10^(digits (9*d+6)).length := by
      rw [digits,List.length_reverse]
      exact Nat.lt_base_pow_length_digits (by decide)
    rw [pow_add]
    apply lt_of_le_of_lt (b:=N*(9*d+6))
    · nlinarith
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right smallN (by omega : 0 < 9*d+6))
        (Nat.mul_le_mul_left _ smallD.le)
  · intro x hx
    exact mem_Ico.mpr ⟨(mem_Icc.mp (sub hx)).1,Nat.lt_succ_of_le (mem_Icc.mp (sub hx)).2⟩

/-- For crowded windows, find a fresh word fitting the current
positions and allowing a nonzero digit after it. Ignore its echo. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Allowed a → (∀ b, Allowed b → a = b ∨ Earlier a b) →
    ∃ B : ℕ, ∀ N ≥ B, ∀ n < N,
    let d := (digits N).length
    let s := startOf a n
    let pos := fun i => startOf a (i+1)+a i-1
    let fits := fun (m : ℕ) (u : ℕ → ℕ) =>
      0 < m ∧ (digits m).length ≤ 3*d ∧ (∀ i < n, a i ≠ m) ∧ (∀ t, u t < 10) ∧
      u (s+(digits m).length) ≠ 0 ∧
      (∀ j : Fin (digits m).length, u (s+j.val) = (digits m).get j) ∧
      (∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i+j.val) = (digits (a i)).get j ∧
        u (pos i+j.val) = (digits (a i)).get j)
    (∀ U ⊆ Icc 1 (3*d), (∀ i < n, ∀ j : Fin (digits (a i)).length, ∀ z ∈ U,
      pos i+j.val ≠ s+z) → U.card ≤ d + (digits (9*d+6)).length) →
    ∃ m u, fits m u

/-- Only on those crowded windows admitting a fresh word, show that
some such word has no digit conflict at its forward copy. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Allowed a → (∀ b, Allowed b → a = b ∨ Earlier a b) →
    ∃ B : ℕ, ∀ N ≥ B, ∀ n < N,
    let d := (digits N).length
    let s := startOf a n
    let pos := fun i => startOf a (i+1)+a i-1
    let fits := fun (m : ℕ) (u : ℕ → ℕ) =>
      0 < m ∧ (digits m).length ≤ 3*d ∧ (∀ i < n, a i ≠ m) ∧ (∀ t, u t < 10) ∧
      u (s+(digits m).length) ≠ 0 ∧
      (∀ j : Fin (digits m).length, u (s+j.val) = (digits m).get j) ∧
      (∀ i < n, ∀ j : Fin (digits (a i)).length,
        u (startOf a i+j.val) = (digits (a i)).get j ∧
        u (pos i+j.val) = (digits (a i)).get j)
    (∀ U ⊆ Icc 1 (3*d), (∀ i < n, ∀ j : Fin (digits (a i)).length, ∀ z ∈ U,
      pos i+j.val ≠ s+z) → U.card ≤ d + (digits (9*d+6)).length) →
    (∃ m u, fits m u) →
    ∃ m u, fits m u ∧ ∀ i < n, ∀ j : Fin (digits (a i)).length,
      ∀ l : Fin (digits m).length,
      pos i+j.val = s+(digits m).length+m-1+l.val →
        (digits m).get l = (digits (a i)).get j

theorem main : H1 → H2 → OMA.R_oeis_a322467_R2.H1 := by
  intro front back a ha lex
  obtain ⟨B,g⟩ := front a ha lex
  obtain ⟨C,h⟩ := back a ha lex
  refine ⟨max B C,?_⟩
  intro N hn n hl
  by_contra! long
  have paid := crowded a ha lex N n hl _ rfl long
  obtain ⟨m,u,⟨pos,w,new,hu,wb,sp,ok⟩,agree⟩ :=
    h N (by omega) n hl paid (g N (by omega) n hl paid)
  have am := min_word a ha lex n m pos new u hu wb sp ok (by
    intro i hi j
    let r := startOf a (i+1)+a i-1+j.val
    let t := startOf a n+(digits m).length+m-1
    by_cases before : r < t
    · exact .inl before
    by_cases after : t+(digits m).length ≤ r
    · exact .inr (.inl after)
    let l : Fin (digits m).length := ⟨r-t,by omega⟩
    have e : r = t + l.val := by simp [l];omega
    exact .inr (.inr ⟨l,e,agree i hi j l e⟩))
  have wl := Nat.le_length_digits_le 10 _ _ am
  simp only [digits,List.length_reverse] at long w
  omega

end OMA.R_oeis_a322467_R2_H1_R1

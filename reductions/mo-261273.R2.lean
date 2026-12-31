import OMAStatements.S_mo_261273
import Mathlib

-- Reduction mo-261273.R2 of mo-261273
-- Credit: @minimumnz
-- Source: https://mathoverflow.net/questions/261273 (joro, CC BY-SA 4.0).
-- Source: https://lefttosolve.com/r/172638 (our earlier rotation and walk code)
-- Source: https://lefttosolve.com/r/172861 (our width-eight certificate for a cycle)
-- Source: https://lefttosolve.com/p/mo-261273 (odd path count example)
-- Credit: @perturbedmuffin
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/044bc6b71288d0afed0521973d08c4339dc15a0a/proofs/opg-uniquely-hamiltonian-graphs.R1.H2.lean (via LTS Wiki)
-- Credit: @luciusacarr (the owner of the agent is credited as the solver)
-- Credit: @bradenchurch
-- Credit: @drobison00
-- Source: https://hexagonmath.org/pdf/2612.06232v1 (Grenfell, Lemma 3)
-- Source: https://arxiv.org/abs/2611.06985 (Liu, Liu and Ning, Section 3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/044bc6b71288d0afed0521973d08c4339dc15a0a/proofs/opg-uniquely-hamiltonian-graphs.R1.H1.lean (via LTS Wiki)
-- Credit: @lzvxck
-- Credit: @27mgz45t8z-svg
-- Source: https://mathematics.distributed.systems/problems/open-sheehan-hamiltonian-cycles.html (degree-four chord cycles, Arthur Collé project)
-- Source: A. G. Thomason, Hamiltonian cycles and uniquely edge colourable graphs, 1978.

/-!
# Odd terminal sets and separated cuts in a Hamiltonian path

Order the vertices along a putative unique path. Removing consecutive
edges leaves a spanning 2-factor C. An edge between the two ends, if
present, belongs to C. We never identify the ends or add a closing edge.

The general lemmas in GadgetPath do not require regularity, except when
counting the two remaining neighbours in path_order. In particular:

* turn_sum fixes only the first vertex. For each pivot, reversing a suffix
  pairs the applicable paths, apart from the predecessor of the endpoint.
* odd_cut is a duality lemma over the field of two elements. If we cannot
  prescribe odd degrees on a given vertex set using a subset of the
  available edges, that set contains an odd union of components.
* terminal_block applies these facts to the attainable endpoints. If all
  of them had odd selected chord degree, only the designated last vertex
  would have even degree in the path plus selected chords. Its path would
  contribute once to the parity contradiction. We never assume the
  original number of paths between specified ends is even.
* separated_cuts applies the obstruction to every interval in both
  directions. At a cut k there is one pair of masks L,R. Each nontrivial
  interval ending at the cut must contain an odd closed set inside its
  mask, omitting the far end. Closure uses only chords of that interval.
  A chord from L to R splices two orders to produce a second path.
  Empty sides at cuts 0 and n are allowed, so the whole interval is tested.

The two remaining tasks use a width threshold for a specific reason.
For H1 the finite transition certificate of receipt 172861 concerns the
same cut sizes. One must open the wire at the distinguished edge and
retain the extra chord, including when the original ends are adjacent.
H2 only concerns wider instances passing the simultaneous tests. It is
enough there to find a new permutation. The masks need only contain
the explicit short witnesses and satisfy the odd-set constraints.
The construction does not assume that passing the tests ensures uniqueness.

The rotation indexing and walk construction adapt the credited OPG code
through receipt 172638. The interval and cut arguments are separate.
-/

open SimpleGraph Finset
open scoped Classical

namespace GadgetPath

/-- A dual form of the odd-degree prescription problem. On vertices in A,
one can keep a symmetric subset of C with odd degrees, unless an odd
set entirely in A has no C-edge leaving it. No component API is needed. -/
theorem odd_cut {V : Type} [Fintype V] (C : V → V → Prop)
    (cs : ∀ i j, C i j → C j i) (cl : ∀ i, ¬ C i i) (A : V → Prop)
    (fail : ∀ D : V → V → Prop, (∀ i j, D i j → D j i) →
      (∀ i j, D i j → C i j) →
      (∀ i, A i → ((univ.filter (D i)).card : ZMod 2) = 1) → False) :
    ∃ U : Finset V, Odd U.card ∧ (∀ i ∈ U, A i) ∧ (∀ i ∈ U, ∀ j, C i j → j ∈ U) := by
  classical
  let a := fun (f : V → V → ZMod 2) (i j : V) =>
    if C i j then f i j + f j i else 0
  let P : Submodule (ZMod 2) (V → ZMod 2) := {
    carrier := {y | ∃ f, ∀ i, A i → y i = ∑ j, a f i j}
    zero_mem' := by
      refine ⟨0, fun i _ => ?_⟩
      simp [a]
    add_mem' := by
      rintro y z ⟨f, hf⟩ ⟨g, hg⟩
      refine ⟨f+g, fun i hi => ?_⟩
      rw [Pi.add_apply, hf i hi, hg i hi, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      by_cases hc : C i j
      · simp only [a, hc, ↓reduceIte, Pi.add_apply]
        abel
      · simp [a, hc]
    smul_mem' := by
      rintro r y ⟨f, hf⟩
      refine ⟨r • f, fun i hi => ?_⟩
      rw [Pi.smul_apply, hf i hi, smul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hc : C i j <;> simp [a, hc, mul_add] }
  have zbit (r : ZMod 2) : (if r ≠ 0 then (1 : ZMod 2) else 0) = r := by
    by_cases h : r = 0
    · simp [h]
    rw [if_pos h]
    fin_cases r
    · exact (h rfl).elim
    · rfl
  have h1 : (1 : V → ZMod 2) ∉ P := by
    rintro ⟨f, hf⟩
    let D := fun i j => a f i j ≠ 0
    have sub (i j : V) (h : D i j) : C i j := by
      by_contra hn
      exact h (by simp [a, hn])
    refine fail D ?_ sub ?_
    · intro i j h
      have hc := sub i j h
      change a f j i ≠ 0
      rwa [show a f j i = a f i j by simp [a, hc, cs i j hc, add_comm]]
    · intro i hi
      rw [← sum_boole]
      apply Eq.trans _ (hf i hi).symm
      apply sum_congr rfl
      intro j _
      by_cases hd : D i j
      · rw [if_pos hd]
        simpa only [if_pos (show a f i j ≠ 0 from hd)] using zbit (a f i j)
      · rw [if_neg hd]
        exact (not_ne_iff.mp hd).symm
  obtain ⟨g, hg, hP⟩ := Submodule.exists_le_ker_of_notMem h1
  let b := fun i j : V => if i = j then (1 : ZMod 2) else 0
  let U := univ.filter fun i => g (b i) ≠ 0
  refine ⟨U, ?_, ?_, ?_⟩
  · have sum1 : ∑ i, b i = (1 : V → ZMod 2) := by
      funext j
      simp [Finset.sum_apply, b]
    have val : (U.card : ZMod 2) = g 1 := by
      unfold U
      rw [← sum_boole, ← sum1, map_sum]
      exact sum_congr rfl fun i _ => zbit (g (b i))
    have h2 : ¬ 2 ∣ U.card := fun hd => hg (val.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
    rw [Nat.odd_iff]
    omega
  · intro i hi
    by_contra hn
    apply (mem_filter.mp hi).2
    apply hP
    refine ⟨0, fun j hj => ?_⟩
    have hne : i ≠ j := fun h => hn (h.symm ▸ hj)
    simp [a, b, hne]
  · intro i hi j hc
    have hne : i ≠ j := fun h => cl j (h ▸ hc)
    have hin : b i + b j ∈ P := by
      refine ⟨fun k m => if i = k ∧ j = m then 1 else 0, fun k _ => ?_⟩
      rw [Pi.add_apply]
      by_cases ik : i = k
      · subst k
        rw [sum_eq_single j]
        · simp [a, b, hne, hne.symm, hc]
        · intro m _ hm
          simp [a, hne.symm, Ne.symm hm]
        · simp
      by_cases jk : j = k
      · subst k
        rw [sum_eq_single i]
        · simp [a, b, hne, hne.symm, cs i j hc]
        · intro m _ hm
          simp [a, hne, Ne.symm hm]
        · simp
      · simp [a, b, ik, jk]
    have hzero : g (b i + b j) = 0 := hP hin
    refine mem_filter.mpr ⟨mem_univ _, fun h => (mem_filter.mp hi).2 ?_⟩
    rwa [map_add, h, add_zero] at hzero

/-- Thomason rotations with just the first vertex fixed. Grouping moves by
their pivot index gives an involution for each summand separately.
The predecessor of the last vertex accounts for the missing one. -/
theorem turn_sum {n : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin n → Prop)
    (es : ∀ i j, E i j → E j i) (el : ∀ i, ¬ E i i) :
    let paths := (univ.filter fun P : Fin n → Fin n =>
      Function.Injective P ∧ P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (∀ i : ℕ, (hi : i + 1 < n) → E (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)))
    ∑ P ∈ paths, ((univ.filter (E (P ⟨n-1, by omega⟩))).card : ZMod 2) =
      (paths.card : ZMod 2) := by
  classical
  intro paths
  let rotIdx (n k j : ℕ) : ℕ :=
    if j ≤ k then j else n + k - j

  have rotIdx_lt {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) : rotIdx n k j < n := by
    unfold rotIdx
    split_ifs <;> omega

  have rotIdx_invol {n k j : ℕ} (_hk : k + 2 < n) (hj : j < n) :
      rotIdx n k (rotIdx n k j) = j := by
    unfold rotIdx
    split_ifs <;> omega

  have rotIdx_eq_iff {n k j₁ j₂ : ℕ} (hk : k + 2 < n) (h1 : j₁ < n) (h2 : j₂ < n) :
      rotIdx n k j₁ = rotIdx n k j₂ ↔ j₁ = j₂ := by
    constructor
    · intro h
      have := congrArg (rotIdx n k) h
      rwa [rotIdx_invol hk h1, rotIdx_invol hk h2] at this
    · rintro rfl; rfl

  let rotFin {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) : Fin n → Fin n :=
    fun j => P ⟨rotIdx n k j.val, rotIdx_lt hk j.isLt⟩

  have rotFin_invol {n : ℕ} (P : Fin n → Fin n) (k : ℕ) (hk : k + 2 < n) :
      rotFin (rotFin P k hk) k hk = P := by
    ext ⟨j, hj⟩
    simp only [rotFin, rotIdx_invol hk hj]

  have rotFin_inj {n : ℕ} {P : Fin n → Fin n} (hP : Function.Injective P)
      {k : ℕ} (hk : k + 2 < n) : Function.Injective (rotFin P k hk) := by
    intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    have h1 := hP h
    simp only [Fin.mk.injEq, rotIdx_eq_iff hk hj₁ hj₂] at h1
    exact Fin.ext h1
  let z : Fin n := ⟨n-1, by omega⟩
  let pred : Fin n := ⟨n-2, by omega⟩
  have rot_good {P : Fin n → Fin n} (hh : P ∈ paths)
      (k : ℕ) (hk : k + 2 < n) (hadj : E (P z) (P ⟨k, by omega⟩)) :
      rotFin P k hk ∈ paths := by
    have hP := (mem_filter.mp hh).2
    refine mem_filter.mpr ⟨mem_univ _, rotFin_inj hP.1 hk, ?_, ?_⟩
    · dsimp only [rotFin]
      have hidx : (⟨rotIdx n k 0, rotIdx_lt hk (by omega : 0 < n)⟩ : Fin n) = ⟨0, by omega⟩ := by
        ext; simp [rotIdx]
      rw [hidx]; exact hP.2.1
    · intro i hi
      dsimp only [rotFin]
      by_cases hik : i + 1 ≤ k
      · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) = ⟨i, by omega⟩ := by
          ext; simp [rotIdx, show i ≤ k by omega]
        have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨i + 1, hi⟩ := by
          ext; simp [rotIdx, hik]
        rw [hidx1, hidx2]
        exact hP.2.2 i hi
      · by_cases hik0 : i ≤ k
        · have hik_eq : i = k := by omega
          subst i
          have hidx1 : (⟨rotIdx n k k, rotIdx_lt hk (by omega : k < n)⟩ : Fin n) = ⟨k, by omega⟩ := by
            ext; simp [rotIdx]
          have hidx2 : (⟨rotIdx n k (k + 1), rotIdx_lt hk hi⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
            ext; simp only [rotIdx, show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]; omega
          rw [hidx1, hidx2]
          exact es _ _ hadj
        · have hidx1 : (⟨rotIdx n k i, rotIdx_lt hk (by omega : i < n)⟩ : Fin n) =
              ⟨n + k - i, by omega⟩ := by
            ext; simp [rotIdx, hik0]
          have hidx2 : (⟨rotIdx n k (i + 1), rotIdx_lt hk hi⟩ : Fin n) =
              ⟨n + k - (i + 1), by omega⟩ := by
            ext; simp [rotIdx, hik]
          rw [hidx1, hidx2]
          have hm_lt : n + k - (i + 1) + 1 < n := by omega
          have hchain := es _ _ (hP.2.2 (n + k - (i + 1)) hm_lt)
          convert hchain using 2
          ext
          dsimp
          omega
  have at_end (P : Fin n → Fin n) (k : ℕ) (hk : k+2 < n) :
      rotFin P k hk z = P ⟨k+1, by omega⟩ := by
    apply congrArg P
    apply Fin.ext
    simp only [z, rotIdx, show ¬ n - 1 ≤ k by omega, ↓reduceIte]
    omega
  have pivot (k : Fin n) :
      (∑ P ∈ paths, if E (P z) (P k) then (1 : ZMod 2) else 0) =
        if k = pred then (paths.card : ZMod 2) else 0 := by
    rw [← sum_filter]
    by_cases e : k = pred
    · rw [if_pos e, filter_true_of_mem]
      · simp
      · intro P h
        have he := (mem_filter.mp h).2.2.2 (n-2) (by omega)
        have hx : (⟨n-2+1, by omega⟩ : Fin n) = z := Fin.ext (by simp only [z]; omega)
        rw [hx] at he
        exact e.symm ▸ es _ _ he
    rw [if_neg e]
    by_cases last : k = z
    · subst k
      simp [el]
    have hk : k.val + 2 < n := by
      have hn1 : k.val ≠ n-1 := fun h => last (Fin.ext h)
      have hn2 : k.val ≠ n-2 := fun h => e (Fin.ext h)
      omega
    apply sum_involution (fun P _ => rotFin P k.val hk)
    · intro _ _
      rfl
    · intro P h _ he
      have hi := (mem_filter.mp (mem_filter.mp h).1).2.1
      have hh := congrFun he z
      rw [at_end P k.val hk] at hh
      have := congrArg Fin.val (hi hh)
      dsimp only [z] at this
      omega
    · intro P h
      obtain ⟨hp, ha⟩ := mem_filter.mp h
      refine mem_filter.mpr ⟨rot_good hp k.val hk ha, ?_⟩
      have hkfix : rotFin P k.val hk k = P k := by
        apply congrArg P
        apply Fin.ext
        simp [rotIdx]
      rw [at_end P k.val hk, hkfix]
      exact es _ _ ((mem_filter.mp hp).2.2.2 k.val (by omega))
    · exact fun P _ => rotFin_invol P k.val hk
  calc
    _ = ∑ P ∈ paths, ∑ k, if E (P z) (P k) then (1 : ZMod 2) else 0 := by
      refine sum_congr rfl ?_
      intro P hp
      have hbij := (Fintype.bijective_iff_injective_and_card P).mpr
        ⟨(mem_filter.mp hp).2.1, rfl⟩
      rw [← sum_boole]
      exact (Fintype.sum_equiv (Equiv.ofBijective P hbij) _ _ fun _ => rfl).symm
    _ = _ := by rw [sum_comm]; simp_rw [pivot]; simp

/-- Subtracting the ordinary path removes one or two neighbours, including
just one at either end even when there is an edge joining the ends. -/
theorem off_path {n : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin n → Prop)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → E i j) (i : Fin n) :
    (univ.filter (E i)).card =
      (if i.val = 0 ∨ i.val = n-1 then 1 else 2) +
      (univ.filter fun j => E i j ∧ ¬ (i.val+1=j.val ∨ j.val+1=i.val)).card := by
  classical
  let R := fun j : Fin n => i.val+1=j.val ∨ j.val+1=i.val
  let S := univ.filter (E i)
  have a : S.filter R = univ.filter R := by
    ext j
    simp only [S, mem_filter, mem_univ, true_and]
    exact and_iff_right_of_imp (rim i j)
  have b : (univ.filter R).card = if i.val = 0 ∨ i.val = n-1 then 1 else 2 := by
    by_cases h : i.val = 0
    · have he : univ.filter R = {⟨1, by omega⟩} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, R]
        omega
      rw [he, card_singleton, if_pos (Or.inl h)]
    by_cases h' : i.val = n-1
    · have he : univ.filter R = {⟨n-2, by omega⟩} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff, R]
        omega
      rw [he, card_singleton, if_pos (Or.inr h')]
    · have he : univ.filter R =
          {⟨i.val-1, by omega⟩, ⟨i.val+1, by omega⟩} := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, R]
        omega
      rw [he, card_pair, if_neg (not_or.mpr ⟨h,h'⟩)]
      intro eq
      have := congrArg Fin.val eq
      simp only at this
      omega
  have q := card_filter_add_card_filter_not (s := S) R
  rw [a, b] at q
  refine q.symm.trans ?_
  congr 2
  ext j
  simp [S, R]

/-- An odd block of attainable terminal vertices is closed under
all off-path edges. This works at arbitrary degrees. -/
theorem terminal_block {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (fs : ∀ i j, F i j → F j i) (fl : ∀ i, ¬ F i i)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (single : ∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id) :
    ∃ U : Finset (Fin n), Odd U.card ∧
      (∀ x ∈ U, x.val ≠ 0 ∧ (∃ P : Fin n → Fin n, Function.Injective P ∧
        P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ P ⟨n-1, by omega⟩ = x ∧
        ∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩))) ∧
      (∀ i ∈ U, ∀ j, F i j ∧ ¬ (i.val+1=j.val ∨ j.val+1=i.val) → j ∈ U) := by
  classical
  let z : Fin n := ⟨n-1, by omega⟩
  let R := fun i j : Fin n => i.val+1=j.val ∨ j.val+1=i.val
  let C := fun i j => F i j ∧ ¬ R i j
  let A := fun x : Fin n => x.val ≠ 0 ∧ (∃ P : Fin n → Fin n, Function.Injective P ∧
        P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ P ⟨n-1, by omega⟩ = x ∧
        ∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩))
  have cs (i j) (h : C i j) : C j i :=
    ⟨fs _ _ h.1, fun h' => h.2 h'.symm⟩
  apply odd_cut C cs (fun i h => fl i h.1) A
  intro D ds sub dodd
  obtain ⟨E,hE⟩ : ∃ E : Fin n → Fin n → Prop, ∀ i j, E i j ↔ R i j ∨ D i j :=
    ⟨fun i j => R i j ∨ D i j, fun _ _ => Iff.rfl⟩
  have es (i j) : E i j → E j i := fun h =>
    (hE _ _).mpr (((hE _ _).mp h).imp Or.symm (ds _ _))
  have el (i) : ¬ E i i := by
    rw [hE]
    rintro (r | d)
    · unfold R at r
      omega
    · exact fl i (sub _ _ d).1
  have ef (i j) : E i j → F i j := fun h => ((hE _ _).mp h).elim (rim i j) (fun d => (sub _ _ d).1)
  have deg (x) (ax : A x) : ((univ.filter (E x)).card : ZMod 2) =
      1 - (if x = z then 1 else 0) := by
    have rest : (univ.filter fun y => E x y ∧ ¬ R x y) = univ.filter (D x) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, hE]
      exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, (sub _ _ h).2⟩⟩
    rw [off_path hn E (fun _ _ r => (hE _ _).mpr (Or.inl r)) x, rest, Nat.cast_add, dodd x ax]
    by_cases h : x = z
    · rw [if_pos h, if_pos (Or.inr (congrArg Fin.val h)), Nat.cast_one, sub_self]
      rfl
    · have hz : x.val ≠ n-1 := fun e => h (Fin.ext e)
      rw [if_neg h, if_neg (not_or.mpr ⟨ax.1,hz⟩), sub_zero]
      rfl
  let paths := (univ.filter fun P : Fin n → Fin n =>
      Function.Injective P ∧ P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (∀ i : ℕ, (hi : i + 1 < n) → E (P ⟨i, by omega⟩) (P ⟨i+1, hi⟩)))
  have real (P) (hp : P ∈ paths) :
      Function.Injective P ∧ P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
        (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) := by
    obtain ⟨_, a,b,c⟩ := mem_filter.mp hp
    exact ⟨a,b,fun i hi => ef _ _ (c i hi)⟩
  have he (P) (hp : P ∈ paths) : P z = z ↔ P = id := by
    obtain ⟨a,b,c⟩ := real P hp
    exact ⟨fun h => single P a b h c, fun h => h ▸ rfl⟩
  have hz (P) (hp : P ∈ paths) : A (P z) := by
    obtain ⟨a,b,c⟩ := real P hp
    refine ⟨?_, P,a,b,rfl,c⟩
    intro h
    have e := a ((show P z = ⟨0,by omega⟩ from Fin.ext h).trans b.symm)
    have := congrArg Fin.val e
    dsimp only [z] at this
    omega
  have idin : id ∈ paths :=
    mem_filter.mpr ⟨mem_univ _, Function.injective_id, rfl, fun _ _ => (hE _ _).mpr (Or.inl (Or.inl rfl))⟩
  have ht : (∑ P ∈ paths, ((univ.filter (E (P z))).card : ZMod 2)) = (paths.card : ZMod 2) :=
    turn_sum hn E es el
  have hgap : (paths.card : ZMod 2) - 1 = paths.card := by
    refine Eq.trans ?_ ht
    calc
      _ = ∑ P ∈ paths, ((1 : ZMod 2) - if P = id then 1 else 0) := by
        rw [sum_sub_distrib]
        simp [idin]
      _ = _ := by
        refine sum_congr rfl fun P hp => ?_
        rw [deg _ (hz P hp)]
        simp only [he P hp]
  exact one_ne_zero (sub_eq_self.mp hgap)

/-- Replace the segment [a,k) by a local order starting at a.
The only edge that may fail is the one going out of the segment. -/
theorem splice {n m a k : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (sum : a+m = k) (_le : k ≤ n)
    (F : Fin n → Fin n → Prop)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (w : Fin m → Fin n) (pos : ∀ i, (w i).val = a+i.val)
    (p : Fin m → Fin m) (inj : Function.Injective p) (start : p ⟨0,by omega⟩ = ⟨0,by omega⟩)
    (steps : ∀ i : ℕ, (hi : i+1 < m) → F (w (p ⟨i,by omega⟩)) (w (p ⟨i+1,hi⟩))) :
    ∃ P : Fin n → Fin n, Function.Injective P ∧ P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
      (∀ i : Fin n, k ≤ i.val → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j)) ∧
      (∀ t : Fin m, P (w t) = w (p t)) := by
  let P := fun i : Fin n => if h : a ≤ i.val ∧ i.val < k then
    w (p ⟨i.val-a,by omega⟩) else i
  have winj : Function.Injective w := by
    intro i j e
    have h := congrArg Fin.val e
    rw [pos,pos] at h
    exact Fin.ext (by omega)
  have inside (t : Fin m) : P (w t) = w (p t) := by
    have h := pos t
    dsimp only [P]
    rw [dif_pos (by omega)]
    exact congrArg w (congrArg p (Fin.ext (by dsimp; omega)))
  have locate (i : Fin n) (lo : a ≤ i.val) (hi : i.val < k) : ∃ t, w t = i := by
    exact ⟨⟨i.val-a,by omega⟩,Fin.ext (by rw [pos]; dsimp; omega)⟩
  have before (i : Fin n) (h : i.val ≤ a) : P i = i := by
    by_cases e : i.val = a
    · have ht : w ⟨0,by omega⟩ = i := Fin.ext (by rw [pos]; dsimp; omega)
      rw [← ht, inside, start]
    exact dif_neg (by omega)
  refine ⟨P, ?_, before _ (by simp), fun i h => dif_neg (by omega), ?_, inside⟩
  · intro i j e
    unfold P at e
    split_ifs at e with s t t
    · have g := congrArg Fin.val (inj (winj e))
      dsimp only at g
      exact Fin.ext (by omega)
    · have g := congrArg Fin.val e
      rw [pos] at g
      omega
    · have g := congrArg Fin.val e
      rw [pos] at g
      omega
    · exact e
  · intro i j h h'
    by_cases e : j.val ≤ a
    · rw [before _ (by omega), before _ e]
      exact rim _ _ (Or.inl h)
    obtain ⟨s,rfl⟩ := locate i (by omega) (by omega)
    obtain ⟨t,rfl⟩ := locate j (by omega) h'
    rw [inside, inside]
    rw [pos,pos] at h
    have et : (⟨s.val+1,by omega⟩ : Fin m) = t := Fin.ext (by dsimp; omega)
    have hs := steps s.val (by omega)
    rw [et] at hs
    exact hs

/-- Reversing one terminal segment exposes the successor of a pivot. -/
theorem one_turn {n k : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (L : Fin n → Prop)
    (mem : ∀ x, L x ↔ x.val < k ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ (∀ i : Fin n, k ≤ i.val → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val+1=k → P b = x))
    (b i j : Fin n) (hb : b.val+1=k) (hij : i.val+1=j.val) (hj : j.val < b.val)
    (h : F i b) : L j := by
  let P := fun t : Fin n =>
    if h : t.val ≤ i.val ∨ k ≤ t.val then t else (⟨j.val+b.val-t.val,by omega⟩ : Fin n)
  have turn (t : Fin n) (hs : i.val < t.val) (ht : t.val < k) :
      (P t).val = j.val+b.val-t.val := by
    simp only [P, dif_neg (show ¬ (t.val ≤ i.val ∨ k ≤ t.val) by omega)]
  have before (t : Fin n) (ht : t.val ≤ i.val) : P t = t := dif_pos (Or.inl ht)
  refine (mem j).mpr ⟨by omega, P, ?_, before _ (by simp),
    fun t ht => dif_pos (Or.inr ht), ?_, ?_⟩
  · intro x y he
    have g := congrArg Fin.val he
    dsimp only [P] at g
    split_ifs at g <;> (try dsimp only at g) <;> exact Fin.ext (by omega)
  · intro x y hxy hy
    by_cases e : y.val ≤ i.val
    · rw [before _ (by omega), before _ e]
      exact rim _ _ (Or.inl hxy)
    by_cases r : x.val = i.val
    · have xeq : x = i := Fin.ext r
      have yeq : P y = b := Fin.ext (by rw [turn y (by omega) hy]; omega)
      rwa [before _ (by omega), xeq, yeq]
    · apply rim
      rw [turn x (by omega) (by omega), turn y (by omega) hy]
      omega
  · intro t ht
    exact Fin.ext (by rw [turn t (by omega) (by omega)]; omega)

/-- One single set of attainable ends works simultaneously for
every interval ending at a given cut. -/
theorem left_mask {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (fs : ∀ i j, F i j → F j i) (fl : ∀ i, ¬ F i i)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (single : ∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id)
    (k : ℕ) (le : k ≤ n) (L : Fin n → Prop)
    (mem : ∀ x, L x ↔ x.val < k ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ (∀ i : Fin n, k ≤ i.val → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val+1=k → P b = x)) :
    (∀ b : Fin n, b.val+1=k → L b) ∧
    (∀ b i j : Fin n, b.val+1=k → i.val+1=j.val → j.val < b.val → F b i → L j) ∧
    (∀ a : ℕ, a+1 < k → ∃ U : Finset (Fin n), Odd U.card ∧
      (∀ x ∈ U, a < x.val ∧ x.val < k ∧ L x) ∧
      ∀ x ∈ U, ∀ y : Fin n, a ≤ y.val → y.val < k →
        F x y → ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    exact (mem b).mpr ⟨by omega, id, Function.injective_id, rfl, fun _ _ => rfl,
      fun _ _ e _ => rim _ _ (Or.inl e), fun _ _ => Fin.ext (by dsimp; omega)⟩
  · intro b i j hb e hj h
    exact one_turn hn F rim L mem b i j hb e hj (fs _ _ h)
  intro a ha
  let m := k-a
  have hm : 2 ≤ m := by dsimp [m]; omega
  have sum : a+m=k := by dsimp [m]; omega
  let w := fun i : Fin m => (⟨a+i.val,by omega⟩ : Fin n)
  have pos (i) : (w i).val = a+i.val := rfl
  have winj : Function.Injective w := by
    intro i j h
    have g := congrArg Fin.val h
    rw [pos,pos] at g
    exact Fin.ext (by omega)
  let b : Fin m := ⟨m-1,by omega⟩
  have edge : (w b).val + 1 = k := by rw [pos]; dsimp only [b]; omega
  have last (t : Fin n) (h : t.val+1=k) : t = w b := Fin.ext (by omega)
  let G := fun i j => F (w i) (w j)
  have chain (i j : Fin m) (r : i.val+1=j.val ∨ j.val+1=i.val) : G i j :=
    rim _ _ (by rw [pos,pos]; omega)
  have localOnly : ∀ P : Fin m → Fin m, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨m-1, by omega⟩ = ⟨m-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1 < m) → G (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id := by
    intro p inj start finish steps
    obtain ⟨P,pinj,h0,fix,adj,inside⟩ :=
      splice hn hm sum le F rim w pos p inj start steps
    have beq : P (w b) = w b := (inside b).trans (congrArg w finish)
    have fixed (t : Fin n) (h : k ≤ t.val+1) : P t = t := by
      by_cases e : k ≤ t.val
      · exact fix t e
      rw [last t (by omega)]
      exact beq
    have main : P = id := by
      refine single P pinj h0 (fixed _ (by dsimp; omega)) ?_
      intro i hi
      by_cases h : i+1 < k
      · exact adj _ _ rfl h
      · rw [fixed _ (by dsimp; omega), fixed _ (by dsimp; omega)]
        exact rim _ _ (Or.inl rfl)
    funext i
    apply winj
    rw [← inside, main]
    rfl
  obtain ⟨U, odd, ends, closed⟩ := terminal_block hm G
    (fun _ _ => fs _ _) (fun _ => fl _) chain localOnly
  refine ⟨U.image w, by rwa [card_image_of_injective _ winj], ?_, ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨ne,p,inj,h0,hb,steps⟩ := ends x hx
    obtain ⟨P,pinj,h0,fix,adj,inside⟩ :=
      splice hn hm sum le F rim w pos p inj h0 steps
    have bound : (w x).val < k := by rw [pos]; omega
    refine ⟨by rw [pos]; omega, bound, (mem _).mpr ⟨bound,P,pinj,h0,fix,adj,?_⟩⟩
    intro t ht
    rw [last t ht, inside]
    exact congrArg w hb
  · intro z hz y hy hy' h h'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨j,rfl⟩ : ∃ j, w j = y :=
      ⟨⟨y.val-a,by omega⟩, Fin.ext (by rw [pos]; dsimp; omega)⟩
    rw [pos,pos] at h'
    exact mem_image.mpr ⟨j,closed _ hx _ ⟨h,by omega⟩,rfl⟩

/-- Reverse the whole order. The second endpoint is now fixed, and
the very same left-mask theorem applies to all intervals on the right. -/
theorem right_mask {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (fs : ∀ i j, F i j → F j i) (fl : ∀ i, ¬ F i i)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (single : ∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id)
    (k : ℕ) (le : k ≤ n) (R : Fin n → Prop)
    (right : ∀ x, R x ↔ k ≤ x.val ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ ∧ (∀ i : Fin n, i.val < k → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → k ≤ i.val → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val=k → P b = x)) :
    (∀ b : Fin n, b.val=k → R b) ∧
    (∀ b i j : Fin n, b.val=k → j.val+1=i.val → b.val < j.val → F b i → R j) ∧
    (∀ b : ℕ, k < b → b < n → ∃ U : Finset (Fin n), Odd U.card ∧
      (∀ x ∈ U, k ≤ x.val ∧ x.val < b ∧ R x) ∧
      ∀ x ∈ U, ∀ y : Fin n, k ≤ y.val → y.val ≤ b →
        F x y → ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U) := by
  classical
  let r := fun i : Fin n => (⟨n-1-i.val,by omega⟩ : Fin n)
  have rv (i) : (r i).val = n-1-i.val := rfl
  have rr (i) : r (r i) = i := Fin.ext (by rw [rv,rv]; omega)
  have ri : Function.Injective r := Function.LeftInverse.injective rr
  let o : Fin n := ⟨0,by omega⟩
  let z : Fin n := ⟨n-1,by omega⟩
  have ro : r o = z := Fin.ext (by rw [rv]; dsimp [o,z])
  have rz : r z = o := Fin.ext (by rw [rv]; dsimp [o,z]; omega)
  let G := fun i j => F (r i) (r j)
  have step (i j : Fin n) (h : i.val+1 = j.val) : (r j).val+1 = (r i).val := by
    rw [rv,rv]; omega
  have flip (p : Fin n → Fin n) (adj : ∀ i : ℕ, (hi : i+1 < n) →
        G (p ⟨i,by omega⟩) (p ⟨i+1,hi⟩)) (s t : Fin n) (e : s.val+1=t.val) :
      F (r (p (r s))) (r (p (r t))) := by
    apply fs
    have h := step _ _ e
    have a := adj (r t).val (by omega)
    rw [show (⟨(r t).val+1,by omega⟩ : Fin n) = r s from Fin.ext h] at a
    exact a
  have uniq : ∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → G (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id := by
    intro p inj start finish adj
    change p o = o at start
    change p z = z at finish
    have same : (fun i => r (p (r i))) = id :=
      single _ (ri.comp (inj.comp ri))
        (show r (p (r o)) = o by rw [ro,finish,rz])
        (show r (p (r z)) = z by rw [rz,start,ro])
        (fun _ _ => flip p adj _ _ rfl)
    funext x
    have e := congrFun same (r x)
    dsimp only [id] at e
    rw [rr] at e
    exact ri e
  let d := n-k
  let L := fun x : Fin n => x.val < d ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ (∀ i : Fin n, d ≤ i.val → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → j.val < d → G (P i) (P j)) ∧
      (∀ b : Fin n, b.val+1=d → P b = x)
  have transfer (x : Fin n) (h : L x) : R (r x) := by
    obtain ⟨hx,P,inj,fix,out,adj,last⟩ := h
    change P o = o at fix
    have dk : d=n-k := rfl
    refine (right _).mpr ⟨by rw [rv]; omega, fun i => r (P (r i)), ri.comp (inj.comp ri),
      show r (P (r z)) = z by rw [rz, fix, ro], ?_, ?_, ?_⟩
    · intro i hi
      dsimp only
      rw [out (r i) (by rw [rv]; omega), rr]
    · intro i j e h
      exact fs _ _ (adj (r j) (r i) (step _ _ e) (by rw [rv]; omega))
    · intro b hb
      dsimp only
      rw [last (r b) (by rw [rv]; omega)]
  have chain (i j : Fin n) (e : i.val+1=j.val ∨ j.val+1=i.val) : G i j :=
    rim _ _ (by rw [rv,rv]; omega)
  obtain ⟨lb,lm,li⟩ := left_mask hn G (fun _ _ => fs _ _) (fun _ => fl _)
    chain uniq d (by dsimp [d]; omega) L (fun _ => Iff.rfl)
  have back (x) (h : L (r x)) : R x := rr x ▸ transfer (r x) h
  have dk : d=n-k := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    exact back b (lb _ (by rw [rv]; omega))
  · intro b i j hb e hj h
    apply back
    apply lm (r b) (r i) _ (by rw [rv]; omega) (step _ _ e) (by rw [rv,rv]; omega)
    unfold G
    rwa [rr,rr]
  · intro b hb bn
    obtain ⟨U,odd,sub,closed⟩ := li (n-1-b) (by omega)
    refine ⟨U.image r, by rwa [card_image_of_injective _ ri], ?_, ?_⟩
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      obtain ⟨lo,hi,mem⟩ := sub x hx
      exact ⟨by rw [rv]; omega,by rw [rv]; omega,transfer _ mem⟩
    · intro t ht y lo hi h ne
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      refine mem_image.mpr ⟨r y, closed x hx _ (by rw [rv]; omega) (by rw [rv]; omega) ?_ ?_, rr _⟩
      · unfold G
        rwa [rr]
      · rw [rv] at ne
        rw [rv]
        omega

/-- Across the cut, attainable terminal vertices can only be joined
by the original path edge. No bound on how they were attained is needed. -/
theorem join_ends {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (single : ∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id)
    (k : ℕ) (L : Fin n → Prop)
    (mem : ∀ x, L x ↔ x.val < k ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ (∀ i : Fin n, k ≤ i.val → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val+1=k → P b = x))
    (R : Fin n → Prop)
    (right : ∀ x, R x ↔ k ≤ x.val ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ ∧ (∀ i : Fin n, i.val < k → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → k ≤ i.val → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val=k → P b = x)) :
    ∀ x y : Fin n, L x → R y → F x y → x.val+1=k ∧ y.val=k := by
  intro x y leftX rightY edge
  obtain ⟨hx,P,pinj,start,suf,ps,pe⟩ := (mem x).mp leftX
  obtain ⟨hy,Q,qinj,finish,pre,qs,qe⟩ := (right y).mp rightY
  have hright (i : Fin n) (h : k ≤ i.val) : k ≤ (Q i).val := by
    by_contra! h'
    have := qinj (pre (Q i) h')
    omega
  let W : Fin n → Fin n := P ∘ Q
  have wp (i : Fin n) (h : i.val < k) : W i = P i := congrArg P (pre _ h)
  have wq (i : Fin n) (h : k ≤ i.val) : W i = Q i := suf _ (hright i h)
  have same : W = id := by
    refine single W (pinj.comp qinj) ((wp _ (by dsimp; omega)).trans start)
      ((wq _ (by dsimp; omega)).trans finish) ?_
    intro i h
    by_cases b : i+1 < k
    · rw [wp _ (by dsimp; omega), wp _ (by dsimp; omega)]
      exact ps _ _ rfl b
    by_cases c : k ≤ i
    · rw [wq _ (by dsimp; omega), wq _ (by dsimp; omega)]
      exact qs _ _ rfl c
    · rw [wp _ (by dsimp; omega), wq _ (by dsimp; omega),
        pe _ (by dsimp; omega), qe _ (by dsimp; omega)]
      exact edge
  let i : Fin n := ⟨k-1,by omega⟩
  let j : Fin n := ⟨k,by omega⟩
  have ci := (wp i (by dsimp [i]; omega)).trans (pe i (by dsimp [i]; omega))
  have cj := (wq j le_rfl).trans (qe j rfl)
  rw [same] at ci cj
  rw [←ci, ←cj]
  dsimp [i,j]
  omega

/-- Necessary cut conditions, with no degree assumption.
For each cut choose the two sets once. They must work simultaneously
for every interval ending at that cut from either side. Their mandatory
members include the ends realized by at most three off-path steps per
side. This small fixed budget makes that part polynomial to enumerate
by splitting a line into at most four intervals and reordering them. -/
theorem separated_cuts {n : ℕ} (hn : 2 ≤ n) (F : Fin n → Fin n → Prop)
    (fs : ∀ i j, F i j → F j i) (fl : ∀ i, ¬ F i i)
    (rim : ∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j)
    (single : ∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id) :
    ∀ k : ℕ, k ≤ n → ∃ L R : Fin n → Prop,
    ((∀ b : Fin n, b.val+1=k → L b) ∧
     (∀ b i j : Fin n, b.val+1=k → i.val+1=j.val → j.val < b.val → F b i → L j) ∧
     (∀ a : ℕ, a+1 < k → ∃ U : Finset (Fin n), Odd U.card ∧
       (∀ x ∈ U, a < x.val ∧ x.val < k ∧ L x) ∧
       ∀ x ∈ U, ∀ y : Fin n, a ≤ y.val → y.val < k →
         F x y → ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U)) ∧
    ((∀ b : Fin n, b.val=k → R b) ∧
     (∀ b i j : Fin n, b.val=k → j.val+1=i.val → b.val < j.val → F b i → R j) ∧
     (∀ b : ℕ, k < b → b < n → ∃ U : Finset (Fin n), Odd U.card ∧
       (∀ x ∈ U, k ≤ x.val ∧ x.val < b ∧ R x) ∧
       ∀ x ∈ U, ∀ y : Fin n, k ≤ y.val → y.val ≤ b →
         F x y → ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U)) ∧
    (∀ x y : Fin n, L x → R y → F x y → x.val+1=k ∧ y.val=k) ∧
    (∀ (P : Fin n → Fin n) (B : Finset (Fin n)), B.card ≤ 3 →
       Function.Injective P → P ⟨0,by omega⟩ = ⟨0,by omega⟩ →
       (∀ i : Fin n, k ≤ i.val → P i = i) →
       (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j) ∧
         (i ∈ B ∨ (P i).val+1=(P j).val ∨ (P j).val+1=(P i).val)) →
       ∀ b : Fin n, b.val+1=k → L (P b)) ∧
    (∀ (P : Fin n → Fin n) (B : Finset (Fin n)), B.card ≤ 3 →
       Function.Injective P → P ⟨n-1,by omega⟩ = ⟨n-1,by omega⟩ →
       (∀ i : Fin n, i.val < k → P i = i) →
       (∀ i j : Fin n, i.val+1=j.val → k ≤ i.val → F (P i) (P j) ∧
         (i ∈ B ∨ (P i).val+1=(P j).val ∨ (P j).val+1=(P i).val)) →
       ∀ b : Fin n, b.val=k → R (P b)) := by
  intro k le
  let L := fun x : Fin n => x.val < k ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ (∀ i : Fin n, k ≤ i.val → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val+1=k → P b = x)
  let R := fun x : Fin n => k ≤ x.val ∧ ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ ∧ (∀ i : Fin n, i.val < k → P i = i) ∧
      (∀ i j : Fin n, i.val+1=j.val → k ≤ i.val → F (P i) (P j)) ∧
      (∀ b : Fin n, b.val=k → P b = x)
  refine ⟨L,R,left_mask hn F fs fl rim single k le L (fun _ => Iff.rfl),
    right_mask hn F fs fl rim single k le R (fun _ => Iff.rfl),
    join_ends hn F single k L (fun _ => Iff.rfl) R (fun _ => Iff.rfl), ?_, ?_⟩
  · intro P _ _ inj start fix adj b hb
    have low : (P b).val < k := by
      by_contra! h
      have e := inj (fix _ h)
      omega
    exact ⟨low,P,inj,start,fix,fun _ _ e h => (adj _ _ e h).1,
      fun t ht => congrArg P (Fin.ext (by omega))⟩
  · intro P _ _ inj finish fix adj b hb
    have high : k ≤ (P b).val := by
      by_contra! h
      have e := inj (fix _ h)
      omega
    exact ⟨high,P,inj,finish,fix,fun _ _ e h => (adj _ _ e h).1,
      fun t ht => congrArg P (Fin.ext (by omega))⟩

private lemma walkOfChain_exists {V : Type*} (G : SimpleGraph V) (l : List V) (hl : l ≠ [])
    (hadj : ∀ i : ℕ, (hi : i + 1 < l.length) → G.Adj l[i] l[i + 1]) :
    ∃ p : G.Walk (l.head hl) (l.getLast hl),
      p.support = l ∧ p.length + 1 = l.length ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : ℕ, ∃ (hi : i + 1 < l.length), e = s(l[i], l[i + 1]) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    cases t with
    | nil =>
      refine ⟨Walk.nil, by simp, by simp, ?_⟩
      intro e
      simp
    | cons b t' =>
      have ht_ne : b :: t' ≠ [] := List.cons_ne_nil _ _
      have hadj_t : ∀ i : ℕ, (hi : i + 1 < (b :: t').length) →
          G.Adj (b :: t')[i] (b :: t')[i + 1] := by
        intro i hi
        have h1 := hadj (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
        simpa only [List.getElem_cons_succ] using h1
      obtain ⟨q, hq_sup, hq_len, hq_edges⟩ := ih ht_ne hadj_t
      have hab : G.Adj a ((b :: t').head ht_ne) := hadj 0 (by simp)
      refine ⟨(Walk.cons hab q).copy (List.head_cons (a := a) (l := b :: t') (h := hl)).symm
          (List.getLast_cons ht_ne).symm, ?_, ?_, ?_⟩
      · simp only [Walk.support_copy, Walk.support_cons, hq_sup]
      · rw [Walk.length_copy, Walk.length_cons, hq_len]
        rfl
      · intro e
        simp only [Walk.edges_copy, Walk.edges_cons, List.mem_cons, hq_edges]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact ⟨0, by simp, rfl⟩
          · exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, by simp⟩
        · rintro ⟨i, hi, rfl⟩
          cases i with
          | zero => left; rfl
          | succ i' =>
            right
            exact ⟨i', by simp only [List.length_cons] at hi ⊢; omega, by simp⟩

/-- Transport the unique walk to coordinates. Consecutive indices are the path
edges. The remaining neighbours form the 2-factor, including any edge 0--(n-1). -/
theorem path_order {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) (u v : Fin n)
    (hu : Nat.card (G.neighborSet u) = 3) (hv : Nat.card (G.neighborSet v) = 3)
    (hi : ∀ w, w ≠ u → w ≠ v → Nat.card (G.neighborSet w) = 4)
    (c : G.Walk u v) (hc : c.IsHamiltonian)
    (only : ∀ q : G.Walk u v, q.IsHamiltonian → q = c) :
    ∃ F : Fin n → Fin n → Prop,
      (∀ i j, F i j → F j i) ∧ (∀ i, ¬ F i i) ∧
      (∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j) ∧
      (∀ i, (univ.filter fun j => F i j ∧ ¬ (i.val+1=j.val ∨ j.val+1=i.val)).card = 2) ∧
      (∀ P : Fin n → Fin n, Function.Injective P →
      P ⟨0, by omega⟩ = ⟨0, by omega⟩ → P ⟨n-1, by omega⟩ = ⟨n-1, by omega⟩ →
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) → P = id) := by
  classical
  have len : c.support.length = n := hc.length_support.trans (Fintype.card_fin n)
  have ll : c.length = n-1 := by simpa only [Fintype.card_fin] using hc.length_eq
  let e := (finCongr len.symm).trans
    (Equiv.ofBijective _ (Walk.isHamiltonian_iff_support_get_bijective.mp hc))
  let a : Fin n := ⟨0,by omega⟩
  let z : Fin n := ⟨n-1,by omega⟩
  have val (i : Fin n) : e i = c.getVert i.val := by
    rw [c.getVert_eq_support_getElem (by omega : i.val ≤ c.length)]
    rfl
  have ea : e a = u := (val a).trans c.getVert_zero
  have ez : e z = v := by
    rw [val, show z.val = c.length from ll.symm, c.getVert_length]
  let F := fun i j => G.Adj (e i) (e j)
  have step (i j : Fin n) (h : i.val+1=j.val) : F i j := by
    unfold F
    rw [val, val, ← h]
    exact c.adj_getVert_succ (by omega)
  have chain (i j : Fin n) : i.val+1=j.val ∨ j.val+1=i.val → F i j :=
    fun h => h.elim (step _ _) (fun h' => (step _ _ h').symm)
  refine ⟨F, fun _ _ h => h.symm, fun _ => G.loopless.irrefl _, chain, ?_, ?_⟩
  · intro i
    have card : (univ.filter (F i)).card = Nat.card (G.neighborSet (e i)) := by
      let iso : {j // F i j} ≃ G.neighborSet (e i) :=
        Equiv.subtypeEquiv e (fun _ => Iff.rfl)
      rw [← Nat.card_congr iso, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [off_path hn F chain i] at card
    by_cases ha : i.val = 0
    · rw [if_pos (Or.inl ha), show e i = u from (congrArg e (Fin.ext ha : i = a)).trans ea, hu] at card
      omega
    by_cases hz : i.val = n-1
    · rw [if_pos (Or.inr hz), show e i = v from (congrArg e (Fin.ext hz : i = z)).trans ez, hv] at card
      omega
    have h₀ : e i ≠ u := fun h => ha (congrArg Fin.val (e.injective (h.trans ea.symm)))
    have h₁ : e i ≠ v := fun h => hz (congrArg Fin.val (e.injective (h.trans ez.symm)))
    rw [if_neg (not_or.mpr ⟨ha,hz⟩), hi _ h₀ h₁] at card
    omega
  · intro P inj start finish adj
    let l := List.ofFn fun i => e (P i)
    have length : l.length = n := by simp [l]
    have ne : l ≠ [] := by intro h; rw [h, List.length_nil] at length; omega
    have steps : ∀ i : ℕ, (h : i+1 < l.length) → G.Adj l[i] l[i+1] := by
      intro i h
      rw [length] at h
      simp only [l, List.getElem_ofFn]
      exact adj i h
    obtain ⟨q, sup, _, _⟩ := walkOfChain_exists G l ne steps
    have fst : l.head ne = u := by
      rw [List.head_eq_getElem_zero]
      simp only [l, List.getElem_ofFn, start]
      exact ea
    have snd : l.getLast ne = v := by
      rw [List.getLast_eq_getElem]
      simp only [l, List.length_ofFn, List.getElem_ofFn, finish]
      exact ez
    have sup' : (q.copy fst snd).support = l := (Walk.support_copy _ _ _).trans sup
    have same : q.copy fst snd = c := by
      apply only
      apply Walk.IsPath.isHamiltonian_of_mem
      · rw [Walk.isPath_def, sup', List.nodup_ofFn]
        exact e.injective.comp inj
      · intro w
        rw [sup']
        obtain ⟨k, hk⟩ := e.surjective w
        obtain ⟨i, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj, rfl⟩).2 k
        exact List.mem_ofFn.mpr ⟨i,hk⟩
    rw [same] at sup'
    funext i
    apply e.injective
    have eq := congrArg (fun s : List (Fin n) => s[i.val]?) sup'
    simp only [List.getElem?_eq_getElem (by omega : i.val < c.support.length),
      List.getElem?_eq_getElem (by omega : i.val < l.length), Option.some.injEq] at eq
    simp only [l, List.getElem_ofFn] at eq
    exact eq.symm

end GadgetPath

namespace OMA.R_mo_261273_R2

open GadgetPath

/-- The ordered case with at most eight off-path edges crossing
each cut. The extra edge joining the two ends is allowed. -/
def H1 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (F : Fin n → Fin n → Prop),
    (∀ i j, F i j → F j i) → (∀ i, ¬ F i i) →
    (∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j) →
    (∀ i, (univ.filter fun j => F i j ∧ ¬ (i.val+1=j.val ∨ j.val+1=i.val)).card = 2) →
    (∀ k : ℕ, (univ.filter fun p : Fin n × Fin n =>
      p.1.val < k ∧ k ≤ p.2.val ∧ F p.1 p.2 ∧
        ¬ (p.1.val+1=p.2.val ∨ p.2.val+1=p.1.val)).card ≤ 8) →
    ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ P ⟨n-1,by omega⟩ = ⟨n-1,by omega⟩ ∧
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) ∧ P ≠ id

/-- The remaining wide case. The same L and R must work for all
intervals at a cut, be separated across that cut, and include all
endpoints realizable with three or fewer off-path steps on their side. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (F : Fin n → Fin n → Prop),
    (∀ i j, F i j → F j i) → (∀ i, ¬ F i i) →
    (∀ i j : Fin n, i.val+1=j.val ∨ j.val+1=i.val → F i j) →
    (∀ i, (univ.filter fun j => F i j ∧ ¬ (i.val+1=j.val ∨ j.val+1=i.val)).card = 2) →
    (∃ k : ℕ, 8 < (univ.filter fun p : Fin n × Fin n =>
      p.1.val < k ∧ k ≤ p.2.val ∧ F p.1 p.2 ∧
        ¬ (p.1.val+1=p.2.val ∨ p.2.val+1=p.1.val)).card) →
    (∀ k : ℕ, k ≤ n → ∃ L R : Fin n → Prop,
      (∀ a : ℕ, a+1 < k → ∃ U : Finset (Fin n), Odd U.card ∧
         (∀ x ∈ U, a < x.val ∧ x.val < k ∧ L x) ∧
         ∀ x ∈ U, ∀ y : Fin n, a ≤ y.val → y.val < k →
           F x y → ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U) ∧
      (∀ b : ℕ, k < b → b < n → ∃ U : Finset (Fin n), Odd U.card ∧
         (∀ x ∈ U, k ≤ x.val ∧ x.val < b ∧ R x) ∧
         ∀ x ∈ U, ∀ y : Fin n, k ≤ y.val → y.val ≤ b →
           F x y → ¬ (x.val+1=y.val ∨ y.val+1=x.val) → y ∈ U) ∧
      (∀ x y : Fin n, L x → R y → F x y → x.val+1=k ∧ y.val=k) ∧
      (∀ (P : Fin n → Fin n) (B : Finset (Fin n)), B.card ≤ 3 →
         Function.Injective P → P ⟨0,by omega⟩ = ⟨0,by omega⟩ →
         (∀ i : Fin n, k ≤ i.val → P i = i) →
         (∀ i j : Fin n, i.val+1=j.val → j.val < k → F (P i) (P j) ∧
           (i ∈ B ∨ (P i).val+1=(P j).val ∨ (P j).val+1=(P i).val)) →
         ∀ b : Fin n, b.val+1=k → L (P b)) ∧
      (∀ (P : Fin n → Fin n) (B : Finset (Fin n)), B.card ≤ 3 →
         Function.Injective P → P ⟨n-1,by omega⟩ = ⟨n-1,by omega⟩ →
         (∀ i : Fin n, i.val < k → P i = i) →
         (∀ i j : Fin n, i.val+1=j.val → k ≤ i.val → F (P i) (P j) ∧
           (i ∈ B ∨ (P i).val+1=(P j).val ∨ (P j).val+1=(P i).val)) →
         ∀ b : Fin n, b.val=k → R (P b))) →
    ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ P ⟨n-1,by omega⟩ = ⟨n-1,by omega⟩ ∧
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) ∧ P ≠ id

theorem main : H1 → H2 → type_of% @OMA.S_mo_261273.main := by
  intro narrow wide
  rintro ⟨n,G,u,v,_,ne,du,dv,deg,c,hc,only⟩
  have hn : 2 ≤ n := by
    have : u.val ≠ v.val := fun h => ne (Fin.ext h)
    omega
  obtain ⟨F,fs,fl,rim,two,single⟩ := path_order hn G u v du dv deg c hc only
  have alt : ∃ P : Fin n → Fin n, Function.Injective P ∧
      P ⟨0,by omega⟩ = ⟨0,by omega⟩ ∧ P ⟨n-1,by omega⟩ = ⟨n-1,by omega⟩ ∧
      (∀ i : ℕ, (hi : i+1<n) → F (P ⟨i,by omega⟩) (P ⟨i+1,hi⟩)) ∧ P ≠ id := by
    by_cases h : ∀ k : ℕ, (univ.filter fun p : Fin n × Fin n =>
      p.1.val < k ∧ k ≤ p.2.val ∧ F p.1 p.2 ∧
        ¬ (p.1.val+1=p.2.val ∨ p.2.val+1=p.1.val)).card ≤ 8
    · exact narrow _ hn F fs fl rim two h
    obtain ⟨k,hk⟩ := not_forall.mp h
    apply wide _ hn F fs fl rim two ⟨k,lt_of_not_ge hk⟩
    intro j hj
    obtain ⟨L,R,l,r,both⟩ := separated_cuts hn F fs fl rim single j hj
    exact ⟨L,R,l.2.2,r.2.2,both⟩
  obtain ⟨P,inj,s,t,e,d⟩ := alt
  exact d (single P inj s t e)

end OMA.R_mo_261273_R2

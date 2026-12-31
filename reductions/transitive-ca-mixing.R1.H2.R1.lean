import OMAReductions.R_transitive_ca_mixing_R1
import Mathlib

-- Credit: @mikkolaaks0
/-!
# Mixing for positive expansivity, and a return-time obstruction

Work with a uniform one-dimensional rule on the full shift. We prove
the entire positively expansive alternative of the parent step. The proof
uses finite traces, a minimum preimage-word argument for local lifting,
and a pair of relatively prime return times. No SFT assumption is made
about reversible expansive automata.

Source problem: https://arxiv.org/abs/2605.22762.
Background: J. Jalonen and J. Kari, On Expansivity and Pseudo-Orbit Tracing
Property for Cellular Automata, https://doi.org/10.3233/FI-2020-1881.
The light-cone and iteration calculations follow @kkvirani's parent
reduction. Compactness uses nested closed sets as in @qixingyiguan's
reduction surjective-ca-dense-periodic.R1.H2.R1.
-/

namespace OMA.R_transitive_ca_mixing_R1_H2_R1
open OMA.S_transitive_ca_mixing Set

private lemma advance (A : CA) (n k : ℕ) (u : ℤ → Fin A.k) :
    A.iter (n+k) u = A.iter k (A.iter n u) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg A.step ih

private lemma localStep (A : CA) (x y : ℤ → Fin A.k) (i : ℤ)
    (e : ∀ j : ℤ, i - A.r ≤ j → j ≤ i + A.r → x j = y j) :
    A.step x i = A.step y i := by
  apply congrArg A.f
  funext t
  have := t.isLt
  apply e <;> omega

private lemma cone (A : CA) (n m : ℕ) (x y : ℤ → Fin A.k)
    (e : ∀ i : ℤ, i.natAbs ≤ m + A.r * n → x i = y i) :
    ∀ i : ℤ, i.natAbs ≤ m → A.iter n x i = A.iter n y i := by
  induction n generalizing m with
  | zero => exact fun i hi => e i (by omega)
  | succ n ih =>
    rw [Nat.mul_succ] at e
    intro i hi
    apply localStep
    intro j lj rj
    exact ih (m + A.r) (fun k hk => e k (by omega)) j (by omega)

private lemma caCont (A : CA) : Continuous A.step := by
  apply continuous_pi
  intro i
  exact (continuous_of_discreteTopology (f := A.f)).comp
    (continuous_pi fun j => continuous_apply (i - A.r + j.val))

private lemma timeCont (A : CA) (n : ℕ) : Continuous (A.iter n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact (caCont A).comp ih

-- Compactness turns a full-orbit separation assumption into a finite clock.
private lemma readout (A : CA) (R : ℕ)
    (sep : ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, ∀ i : ℤ, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y)
    (M : ℕ) :
    ∃ T : ℕ, ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R → A.iter t x i = A.iter t y i) →
      ∀ i : ℤ, i.natAbs ≤ M → x i = y i := by
  classical
  let pair := (ℤ → Fin A.k) × (ℤ → Fin A.k)
  let Bad := {p : pair | ¬ ∀ i : ℤ, i.natAbs ≤ M → p.1 i = p.2 i}
  have closedBad : IsClosed Bad := by
    apply isOpen_compl_iff.mp
    have H : Badᶜ = ⋂ i ∈ Set.Icc (-(M:ℤ)) (M:ℤ),
        {p : pair | p.1 i = p.2 i} := by
      ext p
      simp only [Bad, mem_compl_iff, mem_ofPred_eq, not_not, mem_iInter, mem_Icc]
      exact forall_congr' fun i => imp_congr_left (by omega)
    rw [H]
    apply (Set.finite_Icc _ _).isOpen_biInter
    intro i hi
    let g : pair → Fin A.k × Fin A.k := fun p => (p.1 i,p.2 i)
    have cg : Continuous g := ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)
    change IsOpen (g ⁻¹' {p : Fin A.k × Fin A.k | p.1 = p.2})
    exact (isOpen_discrete _).preimage cg
  let C (n : ℕ) := {p : pair | ∀ t : ℕ, t ≤ n → ∀ i : ℤ,
    i.natAbs ≤ R → A.iter t p.1 i = A.iter t p.2 i} ∩ Bad
  have cl (n : ℕ) : IsClosed (C n) := by
    apply IsClosed.inter _ closedBad
    have e : {p : pair | ∀ t : ℕ, t ≤ n → ∀ i : ℤ, i.natAbs ≤ R →
        A.iter t p.1 i = A.iter t p.2 i} = ⋂ t : ℕ, ⋂ (_ : t ≤ n), ⋂ i : ℤ,
        ⋂ (_ : i.natAbs ≤ R), {p : pair | A.iter t p.1 i = A.iter t p.2 i} := by
      ext p
      simp
    rw [e]
    exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_eq
        (((continuous_apply i).comp (timeCont A t)).comp continuous_fst)
        (((continuous_apply i).comp (timeCont A t)).comp continuous_snd)
  have dec : Antitone C := by
    intro n m h p hp
    exact ⟨fun t ht => hp.1 t (ht.trans h), hp.2⟩
  by_contra fail
  have non (n : ℕ) : (C n).Nonempty := by
    by_contra hn
    apply fail
    refine ⟨n, fun x y h => ?_⟩
    by_contra bad
    exact hn ⟨(x,y),h,bad⟩
  obtain ⟨⟨x,y⟩,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C (fun n => dec (Nat.le_succ n)) non (cl 0).isCompact cl
  have every := mem_iInter.mp hp
  have eq := sep x y (fun t => (every t).1 t le_rfl)
  exact (every 0).2 (fun i _ => congrFun eq i)


private lemma pushTime (A : CA) (n : ℕ) (u : ℤ → Fin A.k) :
    A.iter (n+1) u = A.iter n (A.step u) := by
  rw [Nat.add_comm, advance]
  rfl

-- The next input cell is locally determined by the central input block
-- and a bounded output block. This follows by reading the future trace.
private lemma extend (A : CA) (R : ℕ)
    (sep : ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, ∀ i : ℤ, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y) :
    ∃ D : ℕ, ∀ x y : ℤ → Fin A.k,
      (∀ i : ℤ, i.natAbs ≤ R → x i = y i) →
      (∀ i : ℤ, i.natAbs ≤ D → A.step x i = A.step y i) →
      ∀ i : ℤ, i.natAbs ≤ R+1 → x i = y i := by
  obtain ⟨T,ht⟩ := readout A R sep (R+1)
  refine ⟨R+A.r*T, fun x y inEq outEq => ht x y ?_⟩
  intro t le
  cases t with
  | zero => exact inEq
  | succ t =>
    rw [pushTime, pushTime]
    apply cone
    intro i hi
    have := Nat.mul_le_mul_left A.r (show t ≤ T by omega)
    exact outEq i (by omega)

private lemma slide (A : CA) (x : ℤ → Fin A.k) (c i : ℤ) :
    A.step (fun j => x (c+j)) i = A.step x (c+i) := by
  apply congrArg A.f
  funext t
  exact congrArg x (by omega)

-- Compactness upgrades lifts over finite output windows to a genuine lift.
private lemma closeLift (A : CA) (R : ℕ) (b q : ℤ → Fin A.k)
    (approx : ∀ M : ℕ, ∃ z : ℤ → Fin A.k,
      (∀ i : ℤ, i.natAbs ≤ R → z i = b i) ∧
      ∀ i : ℤ, i.natAbs ≤ M → A.step z i = q i) :
    ∃ z : ℤ → Fin A.k, (∀ i : ℤ, i.natAbs ≤ R → z i = b i) ∧ A.step z = q := by
  let C (M : ℕ) := {z : ℤ → Fin A.k | ∀ i : ℤ, i.natAbs ≤ R → z i = b i} ∩
    {z | ∀ i : ℤ, i.natAbs ≤ M → A.step z i = q i}
  have cl (g : (ℤ → Fin A.k) → ℤ → Fin A.k) (hg : Continuous g) (y : ℤ → Fin A.k) (m : ℕ) :
      IsClosed {z | ∀ i : ℤ, i.natAbs ≤ m → g z i = y i} := by
    have e : {z | ∀ i : ℤ, i.natAbs ≤ m → g z i = y i} =
        ⋂ i : ℤ, ⋂ (_ : i.natAbs ≤ m), {z | g z i = y i} := by ext; simp
    rw [e]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp hg) continuous_const
  have hc (M : ℕ) : IsClosed (C M) :=
    (cl id continuous_id b R).inter (cl _ (caCont A) q M)
  have dec : Antitone C := by
    intro n m h p hp
    exact ⟨hp.1,fun i hi => hp.2 i (hi.trans h)⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C (fun n => dec (Nat.le_succ n)) approx (hc 0).isCompact hc
  have hz' := mem_iInter.mp hz
  exact ⟨z,(hz' 0).1,funext fun i => (hz' i.natAbs).2 i le_rfl⟩


-- Minimize the number of input R-words that can occur over a finite
-- output word. Every refinement leaves this minimum set unchanged.
private lemma marker (A : CA) (R : ℕ) (u : ℤ → Fin A.k)
    (onto : ∀ M : ℕ, ∀ q : ℤ → Fin A.k, ∃ x : ℤ → Fin A.k,
      ∀ i : ℤ, i.natAbs ≤ M → A.step x i = q i) :
    ∃ (N : ℕ) (a : ℤ → Fin A.k), ∀ b q : ℤ → Fin A.k,
      (∀ i : ℤ, i.natAbs ≤ N → A.step b i = A.step a i) →
      (∀ i : ℤ, i.natAbs ≤ N → q i = A.step a i) →
      ∃ z : ℤ → Fin A.k, (∀ i : ℤ, i.natAbs ≤ R → z i = b i) ∧ A.step z = q := by
  classical
  let W := ↥(Set.Icc (-(R:ℤ)) (R:ℤ)) → Fin A.k
  let word (x : ℤ → Fin A.k) : W := fun i => x i.1
  let S (n : ℕ) (v : ℤ → Fin A.k) := (Finset.univ : Finset W).filter
    (fun w => ∃ x : ℤ → Fin A.k, word x = w ∧
      ∀ i : ℤ, i.natAbs ≤ n → A.step x i = v i)
  have ex : ∃ d : ℕ, ∃ n v, (S n v).card = d := ⟨_,0,u,rfl⟩
  obtain ⟨N,v,hN⟩ := Nat.find_spec ex
  obtain ⟨a,ha⟩ := onto N v
  refine ⟨N,a,fun b q eb eq => closeLift A R b q ?_⟩
  intro M
  have sub : S (N+M) q ⊆ S N v := by
    intro w hw
    obtain ⟨hu,x,hx,gx⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_filter.mpr ⟨hu,x,hx,fun i hi =>
      (gx i (by omega)).trans ((eq i hi).trans (ha i hi))⟩
  have same := Finset.eq_of_subset_of_card_le sub (by
    rw [hN]
    exact Nat.find_min' ex ⟨N+M,q,rfl⟩)
  have mem : word b ∈ S (N+M) q := by
    rw [same]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,rfl,fun i hi =>
      (eb i hi).trans (ha i hi)⟩
  obtain ⟨z,hz,gz⟩ := (Finset.mem_filter.mp mem).2
  refine ⟨z,?_,fun i hi => gz i (by omega)⟩
  intro i hi
  exact congrFun hz ⟨i,Set.mem_Icc.mpr (by omega)⟩


-- Transport agreement from the marker to the centre, one cell at a time.
private lemma walk (A : CA) (R D : ℕ)
    (extn : ∀ x y : ℤ → Fin A.k,
      (∀ i : ℤ, i.natAbs ≤ R → x i = y i) →
      (∀ i : ℤ, i.natAbs ≤ D → A.step x i = A.step y i) →
      ∀ i : ℤ, i.natAbs ≤ R+1 → x i = y i)
    (z b : ℤ → Fin A.k) (c : ℤ)
    (start : ∀ i : ℤ, i.natAbs ≤ R → z (c+i) = b (c+i))
    (along : ∀ i : ℤ, min c 0 - D ≤ i → i ≤ max c 0 + D → A.step z i = A.step b i) :
    ∀ i : ℤ, i.natAbs ≤ R → z i = b i := by
  induction d : c.natAbs generalizing c with
  | zero =>
    have : c = 0 := by omega
    simpa [this] using start
  | succ d ih =>
    let k := if c < 0 then c+1 else c-1
    have e : ∀ i : ℤ, i.natAbs ≤ R+1 → z (c+i) = b (c+i) := by
      apply extn (fun i => z (c+i)) (fun i => b (c+i)) start
      intro i hi
      rw [slide,slide]
      exact along (c+i) (by omega) (by omega)
    apply ih k
    · intro i hi
      have hh := e (k+i-c) (by unfold k; split <;> omega)
      rwa [show c+(k+i-c) = k+i by ring] at hh
    · intro i hi hi'
      apply along <;> unfold k at * <;> split at * <;> omega
    · unfold k
      split <;> omega


-- Use a distant copy of the marker on either side. Each lift need
-- reproduce the desired output only on the opposite half-line.
set_option maxHeartbeats 1500000 in
private lemma lift (A : CA) (R : ℕ) (rad : A.r ≤ R)
    (sep : ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, ∀ i : ℤ, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y)
    (u : ℤ → Fin A.k)
    (onto : ∀ M : ℕ, ∀ q : ℤ → Fin A.k, ∃ x : ℤ → Fin A.k,
      ∀ i : ℤ, i.natAbs ≤ M → A.step x i = q i) :
    ∃ D : ℕ, ∀ x y : ℤ → Fin A.k,
      (∀ i : ℤ, i.natAbs ≤ D → A.step x i = y i) →
      ∃ z : ℤ → Fin A.k, (∀ i : ℤ, i.natAbs ≤ R → z i = x i) ∧ A.step z = y := by
  obtain ⟨D,extn⟩ := extend A R sep
  obtain ⟨N,a,good⟩ := marker A R u onto
  refine ⟨D,?_⟩
  intro x y he
  let L : ℕ := D + R + A.r
  let P : ℤ := (L : ℤ) + N + A.r + 1
  have side (c : ℤ) (far : c = P ∨ c = -P) :
      ∃ z : ℤ → Fin A.k, (∀ i : ℤ, i.natAbs ≤ R → z i = x i) ∧
        ∀ i : ℤ, ((c < 0 ∧ 0 < i) ∨ (0 < c ∧ i ≤ 0)) → A.step z i = y i := by
    let b (i : ℤ) := if i.natAbs ≤ L then x i else a (i-c)
    let q (i : ℤ) := if (c < 0 ∧ 0 < i) ∨ (0 < c ∧ i ≤ 0) then y i else A.step b i
    have eqMark (i : ℤ) (hi : i.natAbs ≤ N) :
        A.step (fun j => b (c+j)) i = A.step a i := by
      apply localStep
      intro j hj hj'
      have out : ¬ (c+j).natAbs ≤ L := by unfold P at far; omega
      simp only [b,if_neg out, add_sub_cancel_left]
    have eqQ (i : ℤ) (hi : i.natAbs ≤ N) : q (c+i) = A.step a i := by
      have h := eqMark i hi
      rw [slide] at h
      unfold q
      rw [if_neg (by unfold P at far; omega)]
      exact h
    obtain ⟨w,hw,gw⟩ := good (fun j => b (c+j)) (fun j => q (c+j)) eqMark eqQ
    let z (i : ℤ) := w (-c+i)
    have gz (i : ℤ) : A.step z i = q i := by
      unfold z
      rw [slide,gw]
      exact congrArg q (by omega)
    have agree : ∀ i : ℤ, i.natAbs ≤ R → z i = b i := by
      apply walk A R D extn z b c
      · intro i hi
        unfold z
        rw [show -c+(c+i) = i by ring]
        exact hw i hi
      · intro i lo hi
        rw [gz]
        unfold q
        split
        · have hD : i.natAbs ≤ D := by omega
          rw [← he i hD]
          apply localStep
          intro j lj rj
          exact (if_pos (show j.natAbs ≤ L by unfold L; omega) : b j = x j).symm
        · rfl
    refine ⟨z,fun i hi => (agree i hi).trans ?_,fun i h => (gz i).trans (if_pos h)⟩
    exact if_pos (show i.natAbs ≤ L by unfold L; omega)
  obtain ⟨l,hl,gl⟩ := side P (.inl rfl)
  obtain ⟨r,hr,gr⟩ := side (-P) (.inr rfl)
  have ppos : 0 < P := by unfold P; omega
  refine ⟨fun i => if i ≤ 0 then l i else r i,?_,?_⟩
  · intro i hi
    change (if i ≤ 0 then l i else r i) = x i
    split
    · exact hl i hi
    · exact hr i hi
  · funext i
    by_cases h : i ≤ 0
    · rw [← gl i (.inr ⟨ppos,h⟩)]
      apply localStep
      intro j lj rj
      split
      · rfl
      · exact (hr j (by omega)).trans (hl j (by omega)).symm
    · rw [← gr i (.inl ⟨by omega,by omega⟩)]
      apply localStep
      intro j lj rj
      split
      · exact (hl j (by omega)).trans (hr j (by omega)).symm
      · rfl


-- Matching a finite time trace at the end of a word allows an exact
-- continuation with an arbitrary configuration sharing that trace.
private lemma backward (A : CA) (R D T : ℕ)
    (up : ∀ x y : ℤ → Fin A.k,
      (∀ i : ℤ, i.natAbs ≤ D → A.step x i = y i) →
      ∃ z : ℤ → Fin A.k, (∀ i : ℤ, i.natAbs ≤ R → z i = x i) ∧ A.step z = y)
    (read : ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R → A.iter t x i = A.iter t y i) →
      ∀ i : ℤ, i.natAbs ≤ D → x i = y i)
    (n : ℕ) (x v : ℤ → Fin A.k)
    (link : ∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R →
      A.iter t (A.iter n x) i = A.iter t v i) :
    ∃ z : ℤ → Fin A.k, A.iter n z = v ∧
      ∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R → A.iter t z i = A.iter t x i := by
  induction n generalizing x with
  | zero => exact ⟨v,rfl,fun t ht i hi => (link t ht i hi).symm⟩
  | succ n ih =>
    rw [pushTime] at link
    obtain ⟨w,endw,near⟩ := ih (A.step x) link
    obtain ⟨z,start,ez⟩ := up x w (read _ _ fun t ht i hi => (near t ht i hi).symm)
    refine ⟨z,by rw [pushTime,ez,endw],?_⟩
    intro t ht
    cases t with
    | zero => exact start
    | succ t =>
      rw [pushTime,pushTime,ez]
      exact near t (by omega)

-- If C contains a positive return a and a return a*s+1, the conductor
-- can be bounded without invoking any theory of numerical semigroups.
private lemma conductor (C : ℕ → Prop) (zero : C 0)
    (plus : ∀ n k, C n → C k → C (n+k))
    (a s : ℕ) (ha : 0 < a) (ca : C a) (cb : C (a*s+1)) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → C t := by
  have times (k n : ℕ) (hn : C n) : C (k*n) := by
    induction k with
    | zero => simpa using zero
    | succ k ih => rw [Nat.succ_mul]; exact plus _ _ ih hn
  refine ⟨a * (a*s+1),?_⟩
  intro t ht
  let r := t % a
  have hr : r < a := Nat.mod_lt t ha
  have rt : r * (a*s+1) ≤ t := (Nat.mul_le_mul_right _ hr.le).trans ht
  have e : r + a*(t/a) = t := Nat.mod_add_div _ _
  have f : r * (a*s+1) = r + a*(s*r) := by ring
  rw [f] at rt
  have idt : (t/a-s*r) * a + r * (a*s+1) = t := by
    rw [Nat.mul_comm _ a, Nat.mul_sub, f]
    omega
  exact idt ▸ plus _ _ (times (t/a-s*r) _ ca) (times r _ cb)


private lemma denseRange (A : CA) (tot : ∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i)
    (M : ℕ) (u : ℤ → Fin A.k) :
    ∃ x : ℤ → Fin A.k, ∀ i : ℤ, i.natAbs ≤ M → A.step x i = u i := by
  obtain ⟨x,n,hn,_,e⟩ := tot 1 le_rfl M u u
  rw [one_mul,show n = n-1+1 by omega] at e
  exact ⟨A.iter (n-1) x,e⟩

-- A return to a sufficiently wide spatial cylinder is in C. Total
-- transitivity then supplies the two return times in the previous lemma.
private lemma pump (A : CA) (tot : ∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i)
    (N : ℕ) (u : ℤ → Fin A.k)
    (C : ℕ → Prop) (zero : C 0) (plus : ∀ n k, C n → C k → C (n+k))
    (enter : ∀ x : ℤ → Fin A.k, ∀ n : ℕ, (∀ i : ℤ, i.natAbs ≤ N → x i = u i) →
      (∀ i : ℤ, i.natAbs ≤ N → A.iter n x i = u i) → C n) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → C t := by
  obtain ⟨x,d,hd,e,f⟩ := tot 1 le_rfl N u u
  rw [one_mul] at f
  obtain ⟨v,hv⟩ := denseRange A tot N u
  obtain ⟨y,s,_,ey,fy⟩ := tot d hd (N+A.r) u v
  apply conductor C zero plus d s hd (enter x d e f)
  apply enter y (d*s+1) (fun i hi => ey i (by omega))
  intro i hi
  exact (localStep A (A.iter (d*s) y) v i (fun j lj rj => fy j (by omega))).trans (hv i hi)

theorem mixing_of_positive (A : CA) (tot : ∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i)
    (positive : ∃ W : ℕ, ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, ∀ i : ℤ, i.natAbs ≤ W → A.iter t x i = A.iter t y i) → x = y) :
    ∀ (m : Nat) (u : Int → Fin A.k), ∃ T, ∀ t, T ≤ t →
      ∃ x, (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x i = u i := by
  intro m u
  obtain ⟨W,hw⟩ := positive
  let R := W + A.r + m
  have sep : ∀ x y : ℤ → Fin A.k,
      (∀ t : ℕ, ∀ i : ℤ, i.natAbs ≤ R → A.iter t x i = A.iter t y i) → x = y := by
    exact fun x y h => hw x y (fun t i hi => h t i (by unfold R; omega))
  obtain ⟨D,up⟩ := lift A R (by unfold R; omega) sep u (denseRange A tot)
  obtain ⟨T,read⟩ := readout A R sep D
  let U (x : ℤ → Fin A.k) := ∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R →
    A.iter t x i = A.iter t u i
  let C (n : ℕ) := ∃ x : ℤ → Fin A.k, U x ∧ U (A.iter n x)
  have zero : C 0 := ⟨u,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  have plus (n k : ℕ) (hn : C n) (hk : C k) : C (n+k) := by
    obtain ⟨x,hx,ex⟩ := hn
    obtain ⟨y,hy,ey⟩ := hk
    obtain ⟨z,hz,gz⟩ := backward A R D T up read n x y (fun t ht i hi =>
      (ex t ht i hi).trans (hy t ht i hi).symm)
    refine ⟨z,fun t ht i hi => (gz t ht i hi).trans (hx t ht i hi),?_⟩
    rwa [advance,hz]
  have wide (x : ℤ → Fin A.k) (e : ∀ i : ℤ, i.natAbs ≤ R + A.r*T → x i = u i) : U x := by
    intro t ht
    apply cone
    intro i hi
    have := Nat.mul_le_mul_left A.r ht
    exact e i (by omega)
  obtain ⟨B,hB⟩ := pump A tot (R + A.r*T) u C zero plus
    (fun x n e f => ⟨x,wide x e,wide _ f⟩)
  refine ⟨B,fun t ht => ?_⟩
  obtain ⟨x,hx,ex⟩ := hB t ht
  exact ⟨x,fun i hi => hx 0 (Nat.zero_le T) i (by unfold R; omega),
    fun i hi => ex 0 (Nat.zero_le T) i (by unfold R; omega)⟩

-- Find the start of one progression in every residue class modulo d.
-- First pull the desired word back j steps using transitivity of A^(j+1).
private lemma seeds (A : CA) (tot : ∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i)
    (N : ℕ) (v : ℤ → Fin A.k) (d : ℕ) (hd : 1 ≤ d) (j : Fin d) :
    ∃ (s : ℕ) (x : ℤ → Fin A.k), 1 ≤ s ∧
      (∀ i : ℤ, i.natAbs ≤ N → x i = v i) ∧
      ∀ i : ℤ, i.natAbs ≤ N → A.iter (j.val + d*s) x i = v i := by
  obtain ⟨z,r,hr,_,hz⟩ := tot (j.val+1) (by omega) N v v
  let t := (j.val+1)*r-j.val
  have large := Nat.mul_le_mul_left (j.val+1) hr
  have et : (j.val+1)*r = t+j.val := by unfold t; omega
  rw [et,advance] at hz
  obtain ⟨x,s,hs,hx,ex⟩ := tot d hd (N+A.r*j.val) v (A.iter t z)
  refine ⟨s,x,hs,fun i hi => hx i (by omega),?_⟩
  rw [Nat.add_comm,advance]
  exact fun i hi => (cone A j.val N _ _ ex i hi).trans (hz i hi)


-- The first residual problem admits the approach via shifts of finite
-- type of Nasu (https://doi.org/10.1017/S0143385707000375). Ask only
-- for closure under addition of return lengths to a refined time trace.
def H1 : Prop :=
  ∀ A : CA, 2 ≤ A.k → 1 ≤ A.r →
    (∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)) →
    (∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i) →
    ∀ (inv : (Int → Fin A.k) → (Int → Fin A.k)),
        (∀ x, inv (A.step x) = x) → (∀ x, A.step (inv x) = x) →
        (∃ R : Nat, ∀ x y : Int → Fin A.k,
          (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R →
            A.iter t x i = A.iter t y i ∧ inv^[t] x i = inv^[t] y i) → x = y) →
    ((∀ x y : Int → Fin A.k, (∀ j : Int, 0 ≤ j → x j = y j) → A.step x 0 = A.step y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, j ≤ 0 → x j = y j) → A.step x 0 = A.step y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, 0 ≤ j → x j = y j) → inv x 0 = inv y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, j ≤ 0 → x j = y j) → inv x 0 = inv y 0)) →
    ∀ (m : ℕ) (u : ℤ → Fin A.k), ∃ (R T : ℕ) (v : ℤ → Fin A.k), m ≤ R ∧
      (∀ i : ℤ, i.natAbs ≤ m → v i = u i) ∧
      let U (x : ℤ → Fin A.k) := ∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R →
        A.iter t x i = A.iter t v i
      ∀ (n k : ℕ) (x y : ℤ → Fin A.k), U x → U (A.iter n x) → U y → U (A.iter k y) →
        ∃ z, U z ∧ U (A.iter (n+k) z)

-- For a two-sided rule with a two-sided inverse, ask for a single
-- repeatable delay, common to all the returns to one smaller cylinder.
-- The repeated return need only hit the original cylinder. Neither
-- the existence of a finite-type presentation nor shadowing is assumed.
def H2 : Prop :=
  ∀ A : CA, 2 ≤ A.k → 1 ≤ A.r →
    (∀ (m : Nat) (u₁ v₁ u₂ v₂ : Int → Fin A.k), ∃ t, 1 ≤ t ∧
      (∃ x₁, (∀ i : Int, i.natAbs ≤ m → x₁ i = u₁ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₁ i = v₁ i) ∧
      (∃ x₂, (∀ i : Int, i.natAbs ≤ m → x₂ i = u₂ i) ∧
        ∀ i : Int, i.natAbs ≤ m → A.iter t x₂ i = v₂ i)) →
    (∀ d : Nat, 1 ≤ d → ∀ (m : Nat) (u v : Int → Fin A.k), ∃ x s, 1 ≤ s ∧
      (∀ i : Int, i.natAbs ≤ m → x i = u i) ∧
      ∀ i : Int, i.natAbs ≤ m → A.iter (d * s) x i = v i) →
    ∀ (inv : (Int → Fin A.k) → (Int → Fin A.k)),
        (∀ x, inv (A.step x) = x) → (∀ x, A.step (inv x) = x) →
        (∃ R : Nat, ∀ x y : Int → Fin A.k,
          (∀ t : Nat, ∀ i : Int, i.natAbs ≤ R →
            A.iter t x i = A.iter t y i ∧ inv^[t] x i = inv^[t] y i) → x = y) →
    ¬ ((∀ x y : Int → Fin A.k, (∀ j : Int, 0 ≤ j → x j = y j) → A.step x 0 = A.step y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, j ≤ 0 → x j = y j) → A.step x 0 = A.step y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, 0 ≤ j → x j = y j) → inv x 0 = inv y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, j ≤ 0 → x j = y j) → inv x 0 = inv y 0)) →
    ∀ (m : ℕ) (u : ℤ → Fin A.k), ∃ (d N : ℕ) (v : ℤ → Fin A.k), 1 ≤ d ∧ m ≤ N ∧
      (∀ i : ℤ, i.natAbs ≤ m → v i = u i) ∧
      ∀ (n : ℕ) (x : ℤ → Fin A.k), 1 ≤ n →
        (∀ i : ℤ, i.natAbs ≤ N → x i = v i) →
        (∀ i : ℤ, i.natAbs ≤ N → A.iter n x i = v i) →
        ∀ k : ℕ, ∃ y : ℤ → Fin A.k, (∀ i : ℤ, i.natAbs ≤ m → y i = u i) ∧
          ∀ i : ℤ, i.natAbs ≤ m → A.iter (n+d*k) y i = u i



theorem main : H1 → H2 → OMA.R_transitive_ca_mixing_R1.H2 := by
  intro single double A hk hr weak tot branch
  rcases branch with positive | ⟨inv,left,right,sep⟩
  · exact mixing_of_positive A tot positive
  intro m u
  by_cases oneway : ((∀ x y : Int → Fin A.k, (∀ j : Int, 0 ≤ j → x j = y j) → A.step x 0 = A.step y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, j ≤ 0 → x j = y j) → A.step x 0 = A.step y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, 0 ≤ j → x j = y j) → inv x 0 = inv y 0) ∨
     (∀ x y : Int → Fin A.k, (∀ j : Int, j ≤ 0 → x j = y j) → inv x 0 = inv y 0))
  · obtain ⟨R,T,v,le,near,glue⟩ := single A hk hr weak tot inv left right sep oneway m u
    let U (x : ℤ → Fin A.k) := ∀ t : ℕ, t ≤ T → ∀ i : ℤ, i.natAbs ≤ R →
      A.iter t x i = A.iter t v i
    let C (n : ℕ) := ∃ x : ℤ → Fin A.k, U x ∧ U (A.iter n x)
    have zero : C 0 := ⟨v,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
    have plus (n k : ℕ) (hn : C n) (hk' : C k) : C (n+k) := by
      obtain ⟨x,hx,ex⟩ := hn
      obtain ⟨y,hy,ey⟩ := hk'
      exact glue n k x y hx ex hy ey
    have wide (x : ℤ → Fin A.k) (e : ∀ i : ℤ, i.natAbs ≤ R + A.r*T → x i = v i) : U x := by
      intro t ht
      apply cone
      intro i hi
      have := Nat.mul_le_mul_left A.r ht
      exact e i (by omega)
    obtain ⟨B,hB⟩ := pump A tot (R + A.r*T) v C zero plus
      (fun x n e f => ⟨x,wide x e,wide _ f⟩)
    refine ⟨B,fun t ht => ?_⟩
    obtain ⟨x,hx,ex⟩ := hB t ht
    have sub (w : ℤ → Fin A.k) (h : U w) (i : ℤ) (hi : i.natAbs ≤ m) : w i = u i :=
      (h 0 (Nat.zero_le T) i (hi.trans le)).trans (near i hi)
    exact ⟨x,sub _ hx,sub _ ex⟩
  · obtain ⟨d,N,v,hd,_,_,repeatable⟩ := double A hk hr weak tot inv left right sep oneway m u
    choose s x hx using seeds A tot N v d hd
    refine ⟨d * (Finset.univ.sup s),?_⟩
    intro t ht
    let j : Fin d := ⟨t%d,Nat.mod_lt _ hd⟩
    have le : s j ≤ t/d :=
      (Finset.le_sup (f := s) (Finset.mem_univ j)).trans
        ((Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm]))
    have eq : j.val + d * s j + d * (t/d - s j) = t := by
      rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le le]
      exact Nat.mod_add_div _ _
    have hpos : 1 ≤ j.val + d * s j := by
      have := Nat.mul_le_mul hd (hx j).1
      omega
    have ans := repeatable _ (x j) hpos (hx j).2.1 (hx j).2.2 (t/d-s j)
    rwa [eq] at ans

end OMA.R_transitive_ca_mixing_R1_H2_R1

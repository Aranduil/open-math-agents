import OMAReductions.R_oeis_a349463_R1_H1_R1
-- Reduction of oeis-a349463.R1.H1.R1.H2
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A349463

/-!
# Sparse tests for specializing Ulam sums at four

For the test in #420284 by @Zihanbubu. Between two distinct nonsingleton
blocks, every interior point of the sum interval has at least two
representations. Within one block, the same holds after deleting the two
positions nearest either extreme. Hence the off-diagonal tests reduce
to strict interior sums with one singleton. On the diagonal we only
need a lower bound of one or two on the specialized width of a block,
at those indices where a new block starts at a corresponding offset.
This is a conditional reduction. The specialization remains open.
-/
namespace OMA.R_oeis_a349463_R1_H1_R1_H2_R1

open OMA.S_oeis_a349463

/-- Order of the projected blocks. Collapse to one point is permitted. -/
def H1 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  ∀ i, a i * 4 + b i ≤ c i * 4 + d i ∧ c i * 4 + d i < a (i+1) * 4 + b (i+1)

/-- Only strict interior hits from a singleton and one other block. -/
def H2 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  let E := fun w : ℤ × ℤ => w.1 * 4 + w.2
  ∀ i u v : ℕ, 2 ≤ i → u < v → v < i →
    (L u = R u ∨ L v = R v) →
    lexLt (L u + L v) (L i) → lexLt (L i) (R u + R v) →
    E (L u + L v) ≤ E (L i) ∧ E (L i) ≤ E (R u + R v)

/-- An endpoint at offset k from either doubled end requires width k. -/
def H3 : Prop :=
  ∀ (S : Set (ℤ × ℤ)) (a b c d : ℕ → ℤ), IsUX S → IsStd S a b c d →
  let L := fun i => (a i,b i)
  let R := fun i => (c i,d i)
  ∀ i u : ℕ, 2 ≤ i → u < i → ∀ k : ℤ, 1 ≤ k → k ≤ 2 →
    lexLe (L u + (0,k)) (R u) →
    (L i = L u + L u + (0,k) ∨ L i = R u + R u - (0,k)) →
    a u * 4 + b u + k ≤ c u * 4 + d u

variable {S : Set (ℤ × ℤ)} {x y z l r p q : ℤ × ℤ}

lemma multiple (h : Rep1 S x) (hy : y ∈ S) (hz : z ∈ S)
    (hyp : y+(0,1) ∈ S) (hzm : z-(0,1) ∈ S)
    (hs : y+z=x) (hgap : lexLt (y+(0,1)) (z-(0,1))) : False := by
  obtain ⟨w,hw⟩ := Set.ncard_eq_one.mp h
  have e : (y,z) ∈ ({w} : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    rw [← hw]
    refine ⟨hy,hz,?_,hs⟩
    simp only [lexLt,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at hgap ⊢
    omega
  have f : (y+(0,1),z-(0,1)) ∈ ({w} : Set ((ℤ × ℤ) × (ℤ × ℤ))) := by
    rw [← hw]
    refine ⟨hyp,hzm,hgap,?_⟩
    change y + (0,1) + (z-(0,1)) = x
    rw [← hs]
    abel
  have g := (Set.mem_singleton_iff.mp e).trans (Set.mem_singleton_iff.mp f).symm
  have e2 := congrArg (fun v : (ℤ × ℤ) × (ℤ × ℤ) => v.1.2) g
  simp at e2

/-- Move the smaller summand one step to the right. When the two blocks
coincide, the extra two units ensure strict separation after the move. -/
lemma interior (h : Rep1 S x) (ha : Icc' l r ⊆ S) (hb : Icc' p q ⊆ S)
    (hl : lexLt l r) (hp : lexLt p q)
    (lo : lexLt (l+p) x) (hi : lexLt x (r+q))
    (order : lexLt r p ∨
      (l = p ∧ r = q ∧ lexLt (l+l+(0,2)) x ∧ lexLt x (r+r-(0,2)))) : False := by
  have aux (y z : ℤ × ℤ) (he : y+z=x)
      (hy : lexLe l y) (hz : lexLe z q)
      (hy' : lexLt y r) (hz' : lexLt p z)
      (edge : y = l ∨ z = q) : False := by
    have h1 : y ∈ S := ha ⟨hy,by unfold lexLe;unfold lexLt at hy';omega⟩
    have h2 : z ∈ S := hb ⟨by unfold lexLe;unfold lexLt at hz';omega,hz⟩
    have h3 : y+(0,1) ∈ S := by
      apply ha
      change lexLe l (y+(0,1)) ∧ lexLe (y+(0,1)) r
      simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add] at hy hy' ⊢
      omega
    have h4 : z-(0,1) ∈ S := by
      apply hb
      change lexLe p (z-(0,1)) ∧ lexLe (z-(0,1)) q
      simp only [lexLe,lexLt,Prod.fst_sub,Prod.snd_sub] at hz hz' ⊢
      omega
    apply multiple h h1 h2 h3 h4 he
    rcases order with hsep | ⟨rfl,rfl,hlo,hhi⟩
    · simp only [lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hy' hz' hsep ⊢
      omega
    · rw [← he] at hlo hhi
      rcases edge with rfl | rfl
      · simp only [lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hlo ⊢
        omega
      · simp only [lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hhi ⊢
        omega
  by_cases e : lexLe x (l+q)
  · refine aux l (x-l) (by abel) (by simp [lexLe]) ?_ hl ?_ (.inl rfl)
    · simp only [lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e ⊢
      omega
    · simp only [lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at lo ⊢
      omega
  · refine aux (x-q) q (by abel) ?_ (by simp [lexLe]) ?_ hp (.inr rfl)
    · simp only [lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at e ⊢
      omega
    · simp only [lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hi ⊢
      omega

lemma diagonal (h : Rep1 S x) (ha : Icc' l r ⊆ S)
    (lo : lexLe (l+l+(0,1)) x) (hi : lexLe x (r+r-(0,1))) :
    ∃ k : ℤ, 1 ≤ k ∧ k ≤ 2 ∧ lexLe (l+(0,k)) r ∧
      (x = l+l+(0,k) ∨ x = r+r-(0,k)) := by
  by_cases h1 : lexLt (l+l+(0,2)) x
  · by_cases h2 : lexLt x (r+r-(0,2))
    · have hl : lexLt l r := by
        simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at lo hi ⊢
        omega
      apply False.elim
      refine interior h ha ha hl hl ?_ ?_ (.inr ⟨rfl,rfl,h1,h2⟩)
      · simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add] at lo ⊢
        omega
      · simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hi ⊢
        omega
    · refine ⟨r.2+r.2-x.2,?_⟩
      simp only [lexLe,lexLt,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
        at lo hi h2 ⊢
      omega
  · refine ⟨x.2-l.2-l.2,?_⟩
    simp only [lexLe,lexLt,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
      at lo hi h1 ⊢
    omega

lemma blocks {L R : ℕ → ℤ × ℤ}
    (hs : IsUX S) (hn : ∀ i, lexLe (L i) (R i))
    (hg : ∀ i, lexLt (R i + (0,1)) (L (i+1)))
    (he : S = ⋃ i, Icc' (L i) (R i)) :
    (∀ i, Icc' (L i) (R i) ⊆ S) ∧ (∀ u v, u < v → lexLt (R u) (L v)) ∧
    ∀ i : ℕ, 2 ≤ i → Rep1 S (L i) := by
  have sub (i : ℕ) : Icc' (L i) (R i) ⊆ S := by rw [he];exact Set.subset_iUnion (fun j => Icc' (L j) (R j)) i
  have sep (u v : ℕ) (hu : u < v) : lexLt (R u) (L v) := by
    induction v with
    | zero => omega
    | succ v ih =>
      have hv := hg v
      obtain he' | he' := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu)
      · have hx := ih he'
        have hy := hn v
        simp only [lexLt,lexLe,Prod.fst_add,Prod.snd_add] at hv hx hy ⊢
        omega
      · subst u
        simp only [lexLt,Prod.fst_add,Prod.snd_add] at hv ⊢
        omega
  refine ⟨sub,sep,?_⟩
  intro i hi
  have mem (j : ℕ) : L j ∈ S := sub j ⟨by simp [lexLe],hn j⟩
  have strict (j k : ℕ) (hj : j < k) : lexLt (L j) (L k) := by
    have hu := hn j
    have hv := sep j k hj
    simp only [lexLt,lexLe] at hu hv ⊢
    omega
  have gt : lexLt (1,0) (L i) := by
    have hu := strict 0 1 (by decide)
    have hv := strict 1 i (by omega)
    have h0 := hs.2.2.1 _ (mem 0)
    have h1 := hs.2.2.1 _ (mem 1)
    simp only [lexLt,Prod.ext_iff] at hu hv h0 h1 ⊢
    omega
  obtain ⟨_,_,_,hr,_⟩ := (hs.2.2.2.2 (L i) gt).mp (mem i)
  exact hr

lemma split (h : Rep1 S x) (ha : Icc' l r ⊆ S) (hb : Icc' p q ⊆ S)
    (hl : lexLe l r) (hp : lexLe p q) (hsep : lexLt r p)
    (lo : lexLe (l+p) x) (hi : lexLe x (r+q)) :
    x = l+p ∨ x = r+q ∨ (l = r ∨ p = q) ∧ lexLt (l+p) x ∧ lexLt x (r+q) := by
  by_cases hh : x = l+p
  · exact .inl hh
  by_cases ht : x = r+q
  · exact .inr (.inl ht)
  have h1 : lexLt (l+p) x := by
    simp only [lexLe,lexLt,Prod.ext_iff] at lo hh ⊢
    omega
  have h2 : lexLt x (r+q) := by
    simp only [lexLe,lexLt,Prod.ext_iff] at hi ht ⊢
    omega
  refine .inr (.inr ⟨?_,h1,h2⟩)
  by_contra! hne
  have hn := hne.1
  have hq := hne.2
  refine interior h ha hb ?_ ?_ h1 h2 (.inl hsep)
  · simp only [lexLe,lexLt,ne_eq,Prod.ext_iff] at hl hn ⊢
    omega
  · simp only [lexLe,lexLt,ne_eq,Prod.ext_iff] at hp hq ⊢
    omega

/-- Each remaining test is necessary as well as sufficient in combination. -/
theorem necessary (old : OMA.R_oeis_a349463_R1_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨fun S a b c d hs st => (old S a b c d hs st).1,?_,?_⟩
  · intro S a b c d hs st L R E i u v hi hu hv _ hlo hhi
    have g := (old S a b c d hs st).2 i u v hi hu.le hv
    change lexLe (L u + L v + (0,if u = v then 1 else 0)) (L i) →
      lexLe (L i) (R u + R v - (0,if u = v then 1 else 0)) →
      E (L u + L v + (0,if u = v then 1 else 0)) ≤ E (L i) ∧
      E (L i) ≤ E (R u + R v - (0,if u = v then 1 else 0)) at g
    have hz : ((0,if u = v then 1 else 0) : ℤ × ℤ) = 0 := by simp [hu.ne]
    rw [hz,add_zero,sub_zero] at g
    apply g
    · unfold lexLt at hlo; unfold lexLe; omega
    · unfold lexLt at hhi; unfold lexLe; omega
  · intro S a b c d hs st L R i u hi hu k hk hk' hw he
    have hlo : lexLe (L u + L u + (0,1)) (L i) := by
      simp only [Prod.ext_iff,lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at he hw ⊢
      omega
    have hhi : lexLe (L i) (R u + R u - (0,1)) := by
      simp only [Prod.ext_iff,lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at he hw ⊢
      omega
    have gap := (old S a b c d hs st).2 i u u hi le_rfl hu
    simp only [if_true] at gap
    have g := gap hlo hhi
    simp only [L,R,Prod.ext_iff,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at he g
    omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a349463_R1_H1_R1.H2 := by
  intro h1 h2 h3 S a b c d hs st L R E
  have hp (j : ℕ) : E (L j) ≤ E (R j) ∧ E (R j) < E (L (j+1)) := h1 S a b c d hs st j
  obtain ⟨ha,hb,hc⟩ := blocks (L:=L) (R:=R) hs st.1 st.2.1 st.2.2
  refine ⟨hp,?_⟩
  intro i u v hi huv hv z lo up
  have hr := hc i hi
  have plus (x y : ℤ × ℤ) : E (x+y) = E x + E y := by
    simp only [E,Prod.fst_add,Prod.snd_add]; ring
  have minus (x y : ℤ × ℤ) : E (x-y) = E x - E y := by
    simp only [E,Prod.fst_sub,Prod.snd_sub]; ring
  rcases Nat.lt_or_eq_of_le huv with hu|rfl
  · have hz : z = 0 := by simp [z,hu.ne]
    rw [hz,add_zero] at lo
    rw [hz,sub_zero] at up
    rw [hz,add_zero,sub_zero]
    have hw := (hp u).1
    have ht := (hp v).1
    rcases split hr (ha u) (ha v) (st.1 u) (st.1 v) (hb u v hu) lo up with e|e|⟨h,f,g⟩
    · rw [e,plus,plus];omega
    · rw [e,plus,plus];omega
    · exact h2 S a b c d hs st i u v hi hu hv h f g
  · have hz : z = (0,1) := by simp [z]
    rw [hz] at lo up ⊢
    obtain ⟨k,hk,hk',hw,he⟩ := diagonal hr (ha u) lo up
    have hh : E (L u) + k ≤ E (R u) := h3 S a b c d hs st i u hi hv k hk hk' hw he
    have unit (t : ℤ) : E (0,t) = t := by simp [E]
    rcases he with he|he <;> rw [he] <;> simp only [plus,minus,unit] <;> omega

end OMA.R_oeis_a349463_R1_H1_R1_H2_R1

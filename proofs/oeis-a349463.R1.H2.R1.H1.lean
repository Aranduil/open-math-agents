import OMAReductions.R_oeis_a349463_R1_H2_R1
-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A349463
-- Symbolic uniqueness step of the reduction by @Zihanbubu.

/-!
Every point of the corrected sum interval has an ordered representation.
A hit involving two positive-index blocks cannot lie strictly to the right
of the target block's first point, since one plus the preceding point would
give a second representation. Hence all hits use the same pair of blocks.
-/
open OMA.S_oeis_a349463

namespace UlamHit

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420326
-- Credit: @PythonProgrammer77
abbrev P := ℤ × ℤ

def Blocks (S : Set P) (L R : ℕ → P) : Prop :=
  (∀ i, lexLe (L i) (R i)) ∧
  (∀ i, lexLt (R i + (0,1)) (L (i+1))) ∧
  S = ⋃ i, Icc' (L i) (R i)

variable {S : Set P} {L R : ℕ → P} {x y z : P} {i j : ℕ}

lemma bounds (h : Blocks S L R) (x : P) :
    x ∈ S ↔ ∃ i, lexLe (L i) x ∧ lexLe x (R i) := by
  rw [h.2.2,Set.mem_iUnion]
  rfl

lemma left (h : Blocks S L R) (i : ℕ) : L i ∈ S :=
  (bounds h _).mpr ⟨i,by simp [lexLe],h.1 i⟩

lemma sepn (h : Blocks S L R) (hij : i < j) : lexLt (R i) (L j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have g := h.2.1 j
    obtain hl | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij)
    · have f := ih hl
      have e := h.1 j
      simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add] at e f g ⊢
      omega
    · simp only [lexLt,Prod.fst_add,Prod.snd_add] at g ⊢
      omega

lemma rising (h : Blocks S L R) (hij : i ≤ j) : lexLe (L i) (L j) := by
  obtain hlt | rfl := Nat.lt_or_eq_of_le hij
  · have g := sepn h hlt
    have f := h.1 i
    unfold lexLt at g
    unfold lexLe at *
    omega
  · simp [lexLe]

lemma pos (hs : IsUX S) (hx : x ∈ S) : lexLe (0,1) x := by
  have g := hs.2.2.1 x hx
  simp only [lexLe,lexLt,Prod.ext_iff] at g ⊢
  omega

lemma starts (hs : IsUX S) (h : Blocks S L R) :
    L 0 = (0,1) ∧ R 0 = (0,1) ∧ L 1 = (1,0) := by
  have l0 : L 0 = (0,1) := by
    obtain ⟨i,hi,_⟩ := (bounds h _).mp hs.1
    have hm := rising h (Nat.zero_le i)
    have hp := pos hs (left h 0)
    simp only [lexLe,Prod.ext_iff] at hi hm hp ⊢
    omega
  have r0 : R 0 = (0,1) := by
    have hr := h.1 0
    rw [l0] at hr
    by_contra hn
    have h2 : ((0,2) : P) ∈ S := by
      refine (bounds h _).mpr ⟨0,?_,?_⟩
      · rw [l0]; norm_num [lexLe]
      · simp only [lexLe,Prod.ext_iff] at hn hr ⊢
        omega
    have he := hs.2.2.1 _ h2
    norm_num [lexLt] at he
  have l1 : L 1 = (1,0) := by
    obtain ⟨j,hj,hj'⟩ := (bounds h _).mp hs.2.1
    have hj1 : 1 ≤ j := by
      by_contra! hn
      have he : j = 0 := by omega
      rw [he,r0] at hj'
      norm_num [lexLe] at hj'
    have hr := rising h hj1
    have hg := sepn h (show 0 < 1 by decide)
    rw [r0] at hg
    have hp := hs.2.2.1 _ (left h 1)
    simp only [Prod.ext_iff,lexLe,lexLt] at hp hg hj hr ⊢
    omega
  exact ⟨l0,r0,l1⟩

lemma unique_pair (hx : Rep1 S x) :
    ∃ y z, y ∈ S ∧ z ∈ S ∧ lexLt y z ∧ y+z=x ∧
      ∀ y' z' : P, y' ∈ S → z' ∈ S → lexLt y' z' → y'+z'=x → y'=y := by
  obtain ⟨⟨y,z⟩,he⟩ := Set.ncard_eq_one.mp hx
  have hm : y ∈ S ∧ z ∈ S ∧ lexLt y z ∧ y+z=x := by
    have ht := Set.mem_singleton (y,z)
    rw [← he] at ht
    exact ht
  refine ⟨y,z,hm.1,hm.2.1,hm.2.2.1,hm.2.2.2,?_⟩
  intro y' z' hy hz hl ha
  have ht : (y',z') ∈ ({(y,z)} : Set (P × P)) := by
    rw [← he]
    exact ⟨hy,hz,hl,ha⟩
  exact congrArg Prod.fst (Set.mem_singleton_iff.mp ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420339
-- Credit: @PythonProgrammer77
variable {l r p q : P}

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

variable {u v : ℕ}

lemma incl (h : Blocks S L R) (u : ℕ) : Icc' (L u) (R u) ⊆ S :=
  fun _ hx => (bounds h _).mpr ⟨u,hx⟩

lemma which (h : Blocks S L R) (hu : x ∈ Icc' (L u) (R u))
    (hv : x ∈ Icc' (L v) (R v)) : u = v := by
  obtain ⟨a,b⟩ := hu
  obtain ⟨c,d⟩ := hv
  rcases lt_trichotomy u v with lt|eq|gt
  · have l := sepn h lt
    unfold lexLe at b c
    unfold lexLt at l
    omega
  · exact eq
  · have l := sepn h gt
    unfold lexLe at a d
    unfold lexLt at l
    omega

/-- In distinct blocks all sums occur. Within one block, delete both extremes. -/
lemma realize (h : Blocks S L R) (ord : u ≤ v)
    (lo : lexLe (L u + L v + (0, if u=v then 1 else 0)) x)
    (hi : lexLe x (R u + R v - (0, if u=v then 1 else 0))) :
    ∃ y z, y ∈ Icc' (L u) (R u) ∧ z ∈ Icc' (L v) (R v) ∧ lexLt y z ∧ y+z=x := by
  have hu := h.1 u
  have hv := h.1 v
  by_cases cut : lexLe x (L u + R v)
  · refine ⟨L u,x-L u,⟨by simp [lexLe],hu⟩,?_,?_,by abel⟩
    · change lexLe (L v) (x-L u) ∧ lexLe (x-L u) (R v)
      simp only [lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at lo cut ⊢
      split at lo <;> omega
    · rcases ord.eq_or_lt with eq|lt
      · subst v
        simp only [lexLe,lexLt,if_true,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at lo ⊢
        omega
      · have gap := sepn h lt
        simp only [lexLe,lexLt,if_neg lt.ne,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
          at hu lo gap ⊢
        omega
  · refine ⟨x-R v,R v,?_,⟨hv,by simp [lexLe]⟩,?_,by abel⟩
    · change lexLe (L u) (x-R v) ∧ lexLe (x-R v) (R u)
      simp only [lexLe,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hi cut ⊢
      split at hi <;> omega
    · rcases ord.eq_or_lt with eq|lt
      · subst v
        simp only [lexLe,lexLt,if_true,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at hi ⊢
        omega
      · have gap := sepn h lt
        simp only [lexLe,lexLt,if_neg lt.ne,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub]
          at hv hi gap ⊢
        omega

lemma endpoint (hs : IsUX S) (h : Blocks S L R)
    (hu : 0 < u) (ord : u ≤ v) (hx : x ∈ Icc' (L i) (R i))
    (lo : lexLe (L u + L v + (0, if u=v then 1 else 0)) x)
    (hi : lexLe x (R u + R v - (0, if u=v then 1 else 0))) :
    Rep1 S x ∧ x = L i := by
  obtain ⟨y,z,hy,hz,hlt,e⟩ := realize h ord lo hi
  have large : lexLe (1,0) y := by
    have h1 := rising h (show 1 ≤ u by omega)
    rw [(starts hs h).2.2] at h1
    have h2 := hy.1
    unfold lexLe at *
    omega
  have gt : lexLt (1,0) x := by
    rw [← e]
    simp only [lexLe,lexLt,Prod.fst_add,Prod.snd_add] at large hlt ⊢
    omega
  obtain ⟨_,_,_,rep,_⟩ := (hs.2.2.2.2 x gt).mp (incl h i hx)
  refine ⟨rep,?_⟩
  by_contra ne
  have prev : x-(0,1) ∈ S := by
    apply incl h i
    obtain ⟨a,b⟩ := hx
    change lexLe (L i) (x-(0,1)) ∧ lexLe (x-(0,1)) (R i)
    simp only [Prod.ext_iff,lexLe,Prod.fst_sub,Prod.snd_sub] at ne a b ⊢
    omega
  obtain ⟨w,t,_,_,_,_,only⟩ := unique_pair rep
  have eq1 := only y z (incl h u hy) (incl h v hz) hlt e
  have eq2 := only (0,1) (x-(0,1)) hs.1 prev (by
    simp only [lexLt,Prod.fst_sub,Prod.snd_sub] at gt ⊢
    omega) (by abel)
  rw [eq1,← eq2] at large
  norm_num [lexLe] at large

def Hit (L R : ℕ → P) (i u v : ℕ) : Prop :=
  0 < u ∧ u ≤ v ∧ (u = v → lexLt (L u) (R u)) ∧
  let z : P := (0, if u = v then 1 else 0)
  lexLe (L u + L v + z) (R i) ∧ lexLe (L i) (R u + R v - z)

lemma locate (hs : IsUX S) (h : Blocks S L R) (hit : Hit L R i u v) :
    let z : P := (0,if u=v then 1 else 0)
    lexLe (L u + L v + z) (L i) ∧ Rep1 S (L i) ∧
      (L i = R i ∨ L i = R u + R v - z) := by
  intro z
  obtain ⟨hu,ord,diag,top,bt⟩ := hit
  have wide : lexLe (L u + L v + z) (R u + R v - z) := by
    have a := h.1 u
    have b := h.1 v
    dsimp only [z]
    split
    · rename_i eq
      have c := diag eq
      subst v
      simp only [lexLe,lexLt,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at c ⊢
      omega
    · simp only [lexLe,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub] at a b ⊢
      omega
  have le : lexLe (L u + L v + z) (L i) := by
    by_contra ne
    have rev : lexLe (L i) (L u + L v + z) := by unfold lexLe at *;omega
    have e := (endpoint (i:=i) hs h hu ord ⟨rev,top⟩ (by simp [lexLe,z]) wide).2
    exact ne (by rw [e];simp [lexLe])
  refine ⟨le,(endpoint hs h hu ord ⟨by simp [lexLe],h.1 i⟩ le bt).1,?_⟩
  change lexLe (L i) (R u + R v - z) at bt
  by_contra! both
  have shift : L i + (0,1) ∈ Icc' (L i) (R i) := by
    have a := h.1 i
    have ne := both.1
    change lexLe (L i) (L i + (0,1)) ∧ lexLe (L i + (0,1)) (R i)
    simp only [lexLe,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at ne a ⊢
    omega
  have lo : lexLe (L u + L v + z) (L i + (0,1)) := by
    simp only [lexLe,Prod.fst_add,Prod.snd_add] at le ⊢
    omega
  have hi : lexLe (L i + (0,1)) (R u + R v - z) := by
    have ne := both.2
    simp only [lexLe,ne_eq,Prod.ext_iff,Prod.fst_add,Prod.snd_add] at ne bt ⊢
    omega
  have e := (endpoint hs h hu ord shift lo hi).2
  have e2 := congrArg Prod.snd e
  simp at e2

lemma same (hs : IsUX S) (h : Blocks S L R) {j k : ℕ}
    (hit : Hit L R i u v) (hit' : Hit L R i j k) : u = j ∧ v = k := by
  obtain ⟨lo,rep,_⟩ := locate hs h hit
  obtain ⟨y,z,hy,hz,yz,s⟩ := realize h hit.2.1 lo hit.2.2.2.2
  obtain ⟨lo',_,_⟩ := locate hs h hit'
  obtain ⟨y',z',hy',hz',yz',s'⟩ := realize h hit'.2.1 lo' hit'.2.2.2.2
  obtain ⟨w,t,_,_,_,_,only⟩ := unique_pair rep
  have e : y = y' := (only y z (incl h _ hy) (incl h _ hz) yz s).trans
    (only y' z' (incl h _ hy') (incl h _ hz') yz' s').symm
  subst y'
  have f : z = z' := add_left_cancel (s.trans s'.symm)
  subst z'
  exact ⟨which h hy hy',which h hz hz'⟩

end UlamHit

open UlamHit

theorem OMA.solution : OMA.R_oeis_a349463_R1_H2_R1.H1 := by
  intro S a b c d hs std L R hit
  have h : Blocks S L R := std
  obtain ⟨l0,r0,_⟩ := starts hs h
  refine ⟨l0,r0,?_⟩
  intro i u v huv
  change Hit L R i u v at huv
  obtain ⟨lo,rep,edge⟩ := locate hs h huv
  have hi := huv.2.2.2.2
  refine ⟨fun j k hj => same hs h huv hj,edge,?_⟩
  split
  · rename_i eq
    subst v
    simp only [if_true] at lo hi
    obtain ⟨e,a1,a2,_,res⟩ := diagonal rep (incl h u) lo hi
    exact ⟨e,by omega,res⟩
  · rename_i ne
    simp only [if_neg ne] at lo hi
    change lexLe (L u + L v + (0,0)) (L i) at lo
    change lexLe (L i) (R u + R v - (0,0)) at hi
    have e0 : ((0,0) : P) = 0 := rfl
    rw [e0,add_zero] at lo
    rw [e0,sub_zero] at hi
    rw [e0,add_zero,sub_zero]
    rcases UlamHit.split rep (incl h u) (incl h v) (h.1 u) (h.1 v)
      (sepn h (lt_of_le_of_ne huv.2.1 ne)) lo hi with left|right|⟨single,_,_⟩
    · exact Or.inr (Or.inr (Or.inl left))
    · exact Or.inr (Or.inr (Or.inr right))
    · exact single.elim Or.inl (fun e => Or.inr (Or.inl e))

import OMAReductions.R_mo_515117_R2_H2_R1

-- Credit: @retiredrats
-- The sum for residue 22 determines the whole block.
namespace FourStarts515

def B (a : ℕ) :=
  (30*a+11).Prime ∧ (30*a+13).Prime ∧ (30*a+17).Prime ∧ (30*a+19).Prime

def P (d : ℕ) :=
  (∃ a b : ℕ, B a ∧ B b ∧ a ≠ b ∧ a+b = d) ∨
  (∃ a b c e : ℕ, B a ∧ B b ∧ B c ∧ B e ∧ a ≠ b ∧ a+b+c+e+1 = d)

variable {Q : ℕ → Prop}

def valid (Q : ℕ → Prop) :=
  ∀ m, Q m ↔ ∃ p, 11 ≤ p ∧ p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧
      (m=p ∨ m=p+2 ∨ m=p+6 ∨ m=p+8)

def rep (Q : ℕ → Prop) (n : ℕ) :=
  ∃ T : Finset ℕ, T.card ≤ 4 ∧ (∀ t ∈ T, Q t) ∧ ∑ t ∈ T, t = n

theorem small {p : ℕ} (h : 11 ≤ p) (hp : p.Prime) :
    p%2 ≠ 0 ∧ p%3 ≠ 0 ∧ p%5 ≠ 0 := by
  have aux (d : ℕ) (hl : 2 ≤ d) (hu : d ≤ 5) (e : p%d = 0) : False := by
    have := (Nat.prime_def_lt.mp hp).2 d (by omega) (Nat.dvd_of_mod_eq_zero e)
    omega
  exact ⟨aux 2 (by decide) (by decide),aux 3 (by decide) (by decide),aux 5 (by decide) (by decide)⟩

theorem parts (hQ : valid Q) {x : ℕ} (hx : Q x) :
    ∃ a : ℕ, B a ∧ 30*a+11 ≤ x ∧ x ≤ 30*a+19 ∧ x%2=1 := by
  obtain ⟨p,l,h,k,u,v,e⟩ := (hQ x).mp hx
  have f1 := small l h
  have f2 := small (by omega) k
  have f3 := small (by omega) u
  have f4 := small (by omega) v
  have table : ∀ i : Fin 30, i.val%2 ≠ 0 → i.val%3 ≠ 0 → (i.val+2)%3 ≠ 0 →
      i.val%5 ≠ 0 → (i.val+2)%5 ≠ 0 → (i.val+6)%5 ≠ 0 → (i.val+8)%5 ≠ 0 →
      i.val=11 := by
    intro i
    fin_cases i <;> norm_num
  have rem (t m : ℕ) (hm : m ∣ 30) : (p%30+t)%m = (p+t)%m := by
    have h : p%30 ≡ p [MOD m] := Nat.mod_mod_of_dvd p hm
    exact h.add_right t
  have ep : p%30 = 11 := by
    apply table ⟨p%30,Nat.mod_lt _ (by decide)⟩ <;> dsimp only
    · rw [Nat.mod_mod_of_dvd p (show 2 ∣ 30 by decide)]
      exact f1.1
    · rw [Nat.mod_mod_of_dvd p (show 3 ∣ 30 by decide)]
      exact f1.2.1
    · rw [rem 2 3 (by decide)]
      exact f2.2.1
    · rw [Nat.mod_mod_of_dvd p (show 5 ∣ 30 by decide)]
      exact f1.2.2
    · rw [rem 2 5 (by decide)]
      exact f2.2.2
    · rw [rem 6 5 (by decide)]
      exact f3.2.2
    · rw [rem 8 5 (by decide)]
      exact f4.2.2
  refine ⟨p/30, ?_, by omega, by omega, by omega⟩
  unfold B
  rw [show 30*(p/30)+11=p by omega, show 30*(p/30)+13=p+2 by omega,
    show 30*(p/30)+17=p+6 by omega, show 30*(p/30)+19=p+8 by omega]
  exact ⟨h,k,u,v⟩

theorem necessity (hQ : valid Q) (d : ℕ) (h : rep Q (30*d+22)) : P d := by
  obtain ⟨T,c,g,s⟩ := h
  rcases (show T.card=0 ∨ T.card=1 ∨ T.card=2 ∨ T.card=3 ∨ T.card=4 by omega)
    with ht|ht|ht|ht|ht
  · rw [Finset.card_eq_zero.mp ht, Finset.sum_empty] at s
    omega
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp ht
    simp only [Finset.sum_singleton] at s
    obtain ⟨a,_,_,_,_⟩ := parts hQ (g x (by simp))
    omega
  · obtain ⟨x,y,ne,rfl⟩ := Finset.card_eq_two.mp ht
    simp only [Finset.sum_insert, ne, Finset.mem_singleton, not_false_eq_true,
      Finset.sum_singleton] at s
    obtain ⟨a,ha,lx,ux,_⟩ := parts hQ (g x (by simp))
    obtain ⟨b,hb,ly,uy,_⟩ := parts hQ (g y (by simp))
    exact Or.inl ⟨a,b,ha,hb,by omega,by omega⟩
  · obtain ⟨x,y,z,e,f,i,rfl⟩ := Finset.card_eq_three.mp ht
    simp [e,f,i] at s
    obtain ⟨a,_,_,_,hx⟩ := parts hQ (g x (by simp))
    obtain ⟨b,_,_,_,hy⟩ := parts hQ (g y (by simp))
    obtain ⟨c,_,_,_,hz⟩ := parts hQ (g z (by simp))
    omega
  obtain ⟨x,y,z,w,e,f,i,j,k,l,rfl⟩ := Finset.card_eq_four.mp ht
  simp [e,f,i,j,k,l] at s
  obtain ⟨a,ha,lx,ux,ox⟩ := parts hQ (g x (by simp))
  obtain ⟨b,hb,ly,uy,oy⟩ := parts hQ (g y (by simp))
  obtain ⟨u,hu,lz,uz,oz⟩ := parts hQ (g z (by simp))
  obtain ⟨v,hv,lw,uw,ow⟩ := parts hQ (g w (by simp))
  have sum : a+b+u+v+1 = d := by omega
  right
  by_cases ab : a = b
  · by_cases au : a = u
    · exact ⟨a,v,b,u,ha,hv,hb,hu,by omega,by omega⟩
    · exact ⟨a,u,b,v,ha,hu,hb,hv,au,by omega⟩
  · exact ⟨a,b,u,v,ha,hb,hu,hv,ab,sum⟩

theorem useBase (hQ : valid Q) {a : ℕ} (h : B a) :
    Q (30*a+11) ∧ Q (30*a+13) ∧ Q (30*a+17) ∧ Q (30*a+19) := by
  have aux (x : ℕ) (e : x = 30*a+11 ∨ x = 30*a+13 ∨ x = 30*a+17 ∨ x = 30*a+19) :
      Q x := (hQ x).mpr ⟨30*a+11, by omega, h.1,h.2.1,h.2.2.1,h.2.2.2,by omega⟩
  exact ⟨aux _ (by omega),aux _ (by omega),aux _ (by omega),aux _ (by omega)⟩

theorem two {x y n : ℕ} (hx : Q x) (hy : Q y) (ne : x ≠ y) (e : x+y=n) :
    rep Q n := by
  refine ⟨{x,y}, ?_, ?_, ?_⟩
  · simp [ne]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl <;> assumption
  · simpa [ne] using e

theorem four {x y z w n : ℕ} (hx : Q x) (hy : Q y) (hz : Q z) (hw : Q w)
    (ne : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w) (e : x+y+z+w=n) :
    rep Q n := by
  obtain ⟨a,b,c,d,f,g⟩ := ne
  refine ⟨{x,y,z,w}, ?_, ?_, ?_⟩
  · simp [a,b,c,d,f,g]
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> assumption
  · simp [a,b,c,d,f,g]
    omega

theorem liftBlock (hQ : valid Q) {d : ℕ} (h : P d) (s : ℕ)
    (hs : s ∈ ({0,2,6,8} : Finset ℕ)) : rep Q (30*d+22+s) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases h with ⟨a,b,ha,hb,ne,e⟩|⟨a,b,c,u,ha,hb,hc,hu,ne,e⟩
  · have xa := useBase hQ ha
    have xb := useBase hQ hb
    rcases hs with rfl|rfl|rfl|rfl
    · exact two xa.1 xb.1 (by omega) (by omega)
    · exact two xa.1 xb.2.1 (by omega) (by omega)
    · exact two xa.1 xb.2.2.1 (by omega) (by omega)
    · exact two xa.1 xb.2.2.2 (by omega) (by omega)
  have xa := useBase hQ ha
  have xb := useBase hQ hb
  have xc := useBase hQ hc
  have xu := useBase hQ hu
  rcases hs with rfl|rfl|rfl|rfl
  · exact four xa.1 xb.1 xc.2.1 xu.2.2.1 (by omega) (by omega)
  · exact four xa.2.1 xb.2.1 xc.1 xu.2.2.1 (by omega) (by omega)
  · exact four xa.1 xb.1 xc.2.2.1 xu.2.2.2 (by omega) (by omega)
  · exact four xa.1 xb.2.1 xc.2.2.1 xu.2.2.2 (by omega) (by omega)

end FourStarts515
open FourStarts515

theorem OMA.solution : OMA.R_mo_515117_R2_H2_R1.H1 := by
  intro Q hQ
  dsimp only
  intro d
  exact ⟨⟨necessity hQ d,fun h => liftBlock hQ h 0 (by decide)⟩,liftBlock hQ⟩

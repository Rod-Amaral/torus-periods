import TorusFiveInkCheck
namespace Torus.Mirror.Spin.Ink
open Finset
variable {p a b i j k s t x v:ℕ}

def Left (p a b t x v:ℕ) : Prop := (t*x+a*v*v+b*v)%p=((t+x)*v)%p
def Right (p a b t x v:ℕ) : Prop := (a*t*x+v*v)%p=((a*(t+x)+b)*v)%p

def Law (p a b:ℕ) (D:ℕ→ℕ→ℕ→ℕ→ℕ→ℕ→Prop) (A B:ℕ→Fin 2) : Prop :=
  ∀ t x v, live p a b t=true → live p a b x=true → live p a b v=true →
    t≠x → D p a b t x v → A t=A x → B v=A t

def code (A B:ℕ→Fin 2) (c:Fin 2) (i:ℕ) : Bool :=
  if i%2=0 then decide (A (i/2)=c) else decide (B (i/2)=c)

variable {A B:ℕ→Fin 2}

theorem lit_code {c:Fin 2} (h:lit (code A B c) i) :
    (if i%4<2 then A (i/4) else B (i/4))=c ↔ i%2=1 := by
  have E: i/2/2=i/4:=by omega
  unfold lit code at h
  rw [E] at h
  by_cases L:i%4<2
  · rw [ite_eq_left L]
    rw [ite_eq_left (show i/2%2=0 by omega)] at h
    simpa using h
  rw [ite_eq_right L]
  rw [ite_eq_right (show ¬i/2%2=0 by omega)] at h
  simpa using h

theorem mono_col {x y c:Fin 2} (h:x=c ↔ y=c) : x=y := by
  have T:∀ a b r:Fin 2,(a=r ↔ b=r)→a=b:=by decide
  exact T x y c h

theorem good (l:Law p a b Left A B) (r:Law p a b Right B A) (c:Fin 2) :
    OK p a b (code A B c) := by
  intro i j k d wi wj wk
  have I:=lit_code wi
  have J:=lit_code wj
  have K:=lit_code wk
  simp only [direct,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at d
  obtain ⟨⟨⟨⟨⟨⟨e,s⟩,n⟩,t⟩,x⟩,v⟩,z⟩:=d
  have same:i%2=1↔j%2=1:=by omega
  have diff:¬(i%2=1↔k%2=1):=by omega
  by_cases w:i%4<2
  · rw [ite_eq_left w] at I z
    rw [ite_eq_left (show j%4<2 by omega)] at J
    rw [ite_eq_right (show ¬k%4<2 by omega)] at K
    have H:=l _ _ _ t x v n (beq_iff_eq.mp z) (mono_col (I.trans (same.trans J.symm)))
    rw [H] at K
    exact diff (I.symm.trans K)
  rw [ite_eq_right w] at I z
  rw [ite_eq_right (show ¬j%4<2 by omega)] at J
  rw [ite_eq_left (show k%4<2 by omega)] at K
  have H:=r _ _ _ t x v n (beq_iff_eq.mp z) (mono_col (I.trans (same.trans J.symm)))
  rw [H] at K
  exact diff (I.symm.trans K)

theorem agree (h:Mono p a b) (l:Law p a b Left A B) (r:Law p a b Right B A) :
    ∃ c:Fin 2,∀ t,live p a b t=true → A t=c ∧ B t=c := by
  obtain ⟨u,T⟩:=h
  have W:=T (code A B (A u)) (good l r _) (by simp [code])
  refine ⟨A u,fun t ht=>?_⟩
  simpa [code,show (2*t+1)/2=t by omega,show (2*t+1)%2=1 by omega] using W t ht

#print axioms agree

end Torus.Mirror.Spin.Ink

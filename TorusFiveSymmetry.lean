import TorusFiveFibers

/-! The two inputs of a double color are symmetric about the singleton. -/
namespace Torus.Five.Profile
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {f : K → K} {k a b c x y : K}

def Clean (f : K → K) :=
  ∀ k x y, f x ≠ f k → f y ≠ f k →
    (f x-f k)*(y-k) = (f y-f k)*(x-k) → x = y

theorem swap (p : Parts f c a b) (h : Clean f) (one : ∀ i, f i=c → i=k)
    (fk : f k = c) (fx : f x = a)
    (two : ∀ i, f i=a → i=x ∨ i=y) : (b-c)/(a-c)*(x-k) = y-k := by
  obtain ⟨ca,cb,ab,_,_,_,all⟩ := p
  let r := (b-c)/(a-c)
  have e : r*(a-c) = b-c := div_mul_cancel₀ _ (sub_ne_zero.mpr ca.symm)
  have nx : x ≠ k := fun eq => ca (fk.symm.trans ((congrArg f eq.symm).trans fx))
  have no : r ≠ 0 := div_ne_zero (sub_ne_zero.mpr cb.symm) (sub_ne_zero.mpr ca.symm)
  have ne : r ≠ 1 := fun eq => ab (sub_left_inj.mp (by simpa [eq] using e : a-c=b-c))
  let t := k+r*(x-k)
  have tk : t ≠ k := by simpa [t] using mul_ne_zero no (sub_ne_zero.mpr nx)
  have tx : t ≠ x := by
    intro q
    apply mul_ne_zero (sub_ne_zero.mpr ne) (sub_ne_zero.mpr nx)
    unfold t at q
    linear_combination q
  have g : f t = a := by
    rcases all t with u|u|u
    · exact (tk (one t u)).elim
    · exact u
    apply (tx _).elim
    apply h k t x (by rw [u,fk];exact cb.symm) (by rw [fx,fk];exact ca.symm)
    rw [u,fx,fk]
    unfold t
    linear_combination -(x-k)*e
  have q := (two t g).resolve_left tx
  exact (show r*(x-k) = y-k by unfold t at q;linear_combination q)

theorem symmetry (p : Parts f c a b) (h : Clean f) :
    ∃ k r : K, r ≠ 0 ∧ f k=c ∧ b-c = -(a-c) ∧
      (∀ i, f i=a ↔ (i=k+r ∨ i=k-r)) ∧
      (∀ i, f i=b ↔ (i=k+2*r ∨ i=k-2*r)) := by
  obtain ⟨k,fk,one⟩ := singles p.2.2.2.1
  obtain ⟨x,y,xy,fx,fy,two⟩ := doubles p.2.2.2.2.1
  have e := swap p h one fk fx two
  have v := swap p h one fk fy (y:=x) (fun i hi => (two i hi).symm)
  have slope : (b-c)/(a-c) = -1 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr xy)
    linear_combination e-v
  have bc := (div_eq_iff (sub_ne_zero.mpr p.1.symm)).mp slope
  rw [slope] at e
  let r := x-k
  have rn : r ≠ 0 := sub_ne_zero.mpr (fun eq => p.1 (fk.symm.trans ((congrArg f eq.symm).trans fx)))
  have xx : k+r = x := by unfold r;ring
  have yy : k-r = y := by unfold r;linear_combination e
  refine ⟨k,r,rn,fk,by simpa using bc,?_,?_⟩
  · intro i
    rw [xx,yy]
    exact ⟨two i,fun m => by rcases m with rfl|rfl <;> assumption⟩
  intro i
  have split : (i=k+2*r ∨ i=k-2*r) ↔ i≠k ∧ i≠x ∧ i≠y := by
    rw [← xx,← yy]
    have rule : ∀ k i r : K, r ≠ 0 →
        ((i=k+2*r ∨ i=k-2*r) ↔ i ≠ k ∧ i ≠ k+r ∧ i ≠ k-r) := by decide +kernel
    exact rule k i r rn
  rw [split]
  have z := p.2.2.2.2.2.2 i
  have cb := p.2.1
  have ab := p.2.2.1
  have w := one i
  have m := two i
  grind

#print axioms symmetry
end Torus.Five.Profile

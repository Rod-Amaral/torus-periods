import TorusFiveArborOrbitRayRivuletAct
namespace Torus.Duplex.Ridge.Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}


def affine (a b:F) (A:a≠0):G q:=by
  let g:Perm q:={
    toFun:=Option.map (fun x=>a*x+b)
    invFun:=Option.map (fun y=>(y-b)/a)
    left_inv:=by rintro (_|x) <;> simp [A]
    right_inv:=by rintro (_|x) <;> simp;field_simp;ring}
  refine ⟨g,show valid g from ⟨a,b,0,1,by simpa using A,?_⟩⟩
  rintro (_|x)
  · exact ⟨a,A,by simp [g,top,bot],by simp [g,top,bot]⟩
  exact ⟨1,one_ne_zero,by simp [g,top,bot],by simp [g,top,bot]⟩

@[simp] theorem aff_inf (A:a≠0) (b:F):act (affine a b A) none=none:=rfl

@[simp] theorem aff_eval (A:a≠0) (b x:F):
    act (affine a b A) (some x)=some (a*x+b):=rfl

def invert:Pt q→Pt q
  | none=>some 0
  | some x=>if x=0 then none else some x⁻¹

theorem invert_twice (p:Pt q):invert (invert p)=p:=by
  rcases p with _|x
  · simp [invert]
  by_cases H:x=0 <;> simp [invert,H]

def mirror (q:ℕ) [Fact q.Prime]:G q:=by
  let g:Perm q:=⟨invert,invert,invert_twice,invert_twice⟩
  refine ⟨g,show valid g from ⟨0,1,1,0,by simp,?_⟩⟩
  rintro (_|x)
  · exact ⟨1,one_ne_zero,by simp [g,invert,top,bot],by simp [g,invert,top,bot]⟩
  by_cases H:x=0
  · exact ⟨1,one_ne_zero,by simp [g,invert,H,top,bot],by simp [g,invert,H,top,bot]⟩
  exact ⟨x,H,by simp [g,invert,H,top,bot],by simp [g,invert,H,top,bot]⟩

@[simp] theorem mir_eval (p:Pt q):act (mirror q) p=invert p:=rfl

theorem reaches (p:Pt q):∃g:G q,act g p=none:=by
  rcases p with _|x
  · exact ⟨1,rfl⟩
  exact ⟨mirror q*affine 1 (-x) one_ne_zero,by simp [act_mul,invert]⟩

theorem orient (H:p≠r):∃g:G q,act g p=none ∧ act g r=some 0:=by
  obtain ⟨g,L⟩:=reaches p
  cases E:act g r with
  | none=>exact False.elim (H (inj g (L.trans E.symm)))
  | some x=>exact ⟨affine 1 (-x) one_ne_zero*g,by simp [act_mul,L],by simp [act_mul,E]⟩

end
end Torus.Duplex.Ridge.Rivulet

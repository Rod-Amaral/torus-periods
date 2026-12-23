import TorusFiveChainGridPrice
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

theorem unit64 (a:ℤ) (h:a%2=1) : ∃u:ℤ,a*u ≡ 1 [ZMOD 64]:=by
  let r:=a%64
  have E:∀j:Fin 64,j.val%2=1→j.val*j.val^15%64=1:=by decide +kernel
  have A:=E ⟨r.toNat,by unfold r;omega⟩ (by dsimp only;unfold r;omega)
  dsimp only at A
  refine ⟨(r.toNat:ℤ)^15,?_⟩
  have q:a ≡ r.toNat [ZMOD 64]:=by unfold Int.ModEq r;omega
  refine (q.mul_right _).trans ?_
  unfold Int.ModEq
  norm_cast

theorem prod_odd {a b:ℤ} (ha:a%2=1) (hb:b%2=1) : (a*b)%2=1:=by
  have e: a=2*(a/2)+1:=by omega
  rw [show a*b=2*(a/2*b)+b by linear_combination b*e]
  omega

variable {a b c d:ℤ}

def act (a b c d:ℤ) (z:Point) : Point :=
  (a*z.1+b*z.2,4*c*z.1+d*z.2)

theorem unwind (ha:a%2=1) (hd:d%2=1) (b c:ℤ) {P Q R:Point}
    (line:Line 16 64 (act a b c d P) (act a b c d Q) (act a b c d R)) :
    Line 16 64 P Q R:=by
  obtain ⟨e,he⟩:=unit64 (a*d-4*b*c) (by have:=prod_odd ha hd;rw [mul_assoc 4];omega)
  obtain ⟨j,k,s,t,ax,ay,bx,by'⟩:=line
  have undo {l:ℤ} {W:Point}
      (x:(act a b c d W).1-(act a b c d P).1 ≡ l*s [ZMOD (16:ℕ)])
      (y:(act a b c d W).2-(act a b c d P).2 ≡ l*t [ZMOD (64:ℕ)]) :
      W.1-P.1 ≡ l*((d*s-b*t)*e) [ZMOD (16:ℕ)] ∧
      W.2-P.2 ≡ l*((a*t-4*c*s)*e) [ZMOD (64:ℕ)] := by
    have X:=((x.mul_left d).sub ((y.of_dvd (by decide:(16:ℤ)∣64)).mul_left b)).mul_right e
    have Y:=((y.mul_left a).sub ((x.mul_left' (c:=4)).mul_left c)).mul_right e
    simp only [act] at X Y
    have Z:=he.of_dvd (by decide:(16:ℤ)∣64)
    constructor
    · have h:=(Z.mul_left (W.1-P.1)).symm
      rw [mul_one] at h
      refine h.trans ?_
      convert X using 1 <;> ring
    · have h:=(he.mul_left (W.2-P.2)).symm
      rw [mul_one] at h
      refine h.trans ?_
      convert Y using 1 <;> ring
  exact ⟨j,k,_,_,(undo ax ay).1,(undo ax ay).2,(undo bx by').1,(undo bx by').2⟩

def Board.twist (B:Board) (a b c d:ℤ) (ha:a%2=1) (hd:d%2=1) : Board :=
  ⟨fun i=>act a b c d (B.pt i),fun i j k ij ik jk L=>B.ok i j k ij ik jk (unwind ha hd b c L)⟩

def Board.move (B:Board) (x y:ℤ) : Board where
  pt i:=(B.x i-x,B.y i-y)
  ok:=by
    intro i j k ij ik jk L
    apply B.ok i j k ij ik jk
    simpa only [Line,Board.x,Board.y,sub_sub_sub_cancel_right] using L

#print axioms unwind
end

end Torus.Chain

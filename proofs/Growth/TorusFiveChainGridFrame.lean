import TorusFiveChainGridTwist
namespace Torus.Chain
open Torus.Sixteen Torus.Weave Finset

open scoped Classical
noncomputable section

structure Aligned (B A:Board) : Prop where
  low : ∀i,A.y i%2=B.y i%2
  horiz : ∀i,B.y i%2=0→A.x i%2=B.x i%2
  vert : ∀i,B.y i%2=0→A.y i%4=B.y i%4

variable {B A:Board} {i j k:I23}

theorem aligned_twist (B:Board) (a b c d:ℤ) (ha:a%2=1) (hd:d%2=1) :
    Aligned B (B.twist a b c d ha hd):=by
  constructor
  · intro i
    change (4*c*B.x i+d*B.y i)%2=B.y i%2
    rw [mul_assoc 4,Int.add_emod,Int.mul_emod d,hd,one_mul];omega
  · intro i yi
    change (a*B.x i+b*B.y i)%2=B.x i%2
    rw [Int.add_emod,Int.mul_emod a,ha,one_mul,Int.mul_emod b,yi,mul_zero]
    omega
  intro i yi
  change (4*c*B.x i+d*B.y i)%4=B.y i%4
  have E: d*B.y i=B.y i+4*(d/2*(B.y i/2)):=by
    have q:d=1+2*(d/2):=by omega
    have r:B.y i=2*(B.y i/2):=by omega
    linear_combination B.y i*q+2*(d/2)*r
  rw [E,mul_assoc 4];omega

theorem Aligned.band (a:Aligned B A) (c:ℤ) : A.band c=B.band c:=by
  ext j
  rw [A.band_mem,B.band_mem,a.low]
theorem Aligned.zone (a:Aligned B A) (r:ℤ) : A.zone 0 r=B.zone 0 r:=by
  ext j
  rw [A.zone_mem,B.zone_mem,a.low]
  exact and_congr_right (fun h=>by rw [a.horiz _ h])
theorem Aligned.part (a:Aligned B A) (r d:ℤ) : A.part r d=B.part r d:=by
  ext j
  rw [A.part_mem,B.part_mem,a.low]
  by_cases e:B.y j%2=0
  · rw [a.horiz _ e,a.vert _ e]
  simp [e]

def Board.At (B:Board) (i:I23) (x y:ℤ) := B.x i ≡ x [ZMOD 16] ∧ B.y i ≡ y [ZMOD 64]

theorem Board.At.key {x y:ℤ} (e:B.At i x y) :
    B.key i=ix (x%16).toNat (y%64).toNat:=by
  change ix (B.x i%16).toNat (B.y i%64).toNat=_
  rw [show B.x i%16=x%16 from e.1,show B.y i%64=y%64 from e.2]

theorem Board.frame (B:Board) (h:B.At i 0 0) (x:B.x j%2=1) (t:ℤ) (q:B.y j%4=t) :
    ∃A:Board,Aligned B A ∧ A.At i 0 0 ∧ A.At j 1 t:=by
  obtain ⟨a,g⟩:=unit64 _ x
  have ha:a%2=1:=by
    rw [Int.modEq_iff_dvd] at g
    obtain ⟨u,hu⟩:=g
    have E:B.x j=2*(B.x j/2)+1:=by omega
    rw [show B.x j*a=2*(B.x j/2*a)+a by linear_combination a*E] at hu
    omega
  let c:=(t-B.y j)/4*a
  refine ⟨_,aligned_twist B a 0 c 1 ha rfl,?_,?_⟩
  · have l:=h.1.mul_left a
    have r:=((h.1.mul_left' (c:=4)).mul_left c).add h.2
    refine ⟨?_,?_⟩
    · change a*B.x i+0*B.y i ≡ 0 [ZMOD 16]
      simpa using l
    change 4*c*B.x i+1*B.y i ≡ 0 [ZMOD 64]
    simpa [mul_assoc,mul_left_comm,mul_comm] using r
  constructor
  · change a*B.x j+0*B.y j ≡ 1 [ZMOD 16]
    simpa [mul_comm] using g.of_dvd (by decide:(16:ℤ)∣64)
  change 4*c*B.x j+1*B.y j ≡ t [ZMOD 64]
  have z:4*((t-B.y j)/4)=t-B.y j:=by omega
  have e:4*c*B.x j=(t-B.y j)*(B.x j*a):=by
    unfold c
    linear_combination (B.x j*a)*z
  rw [e,one_mul]
  simpa using (g.mul_left (t-B.y j)).add_right (B.y j)

#print axioms Board.frame
end

end Torus.Chain

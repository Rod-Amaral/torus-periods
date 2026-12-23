import TorusFiveArborGridHeavy
namespace Torus.Chain.Canopy
open Finset Torus.Tree Torus.Pencil Torus.Square Torus.Pencil.Arbor.Depth.Orders
open scoped Classical
variable {p n m t d a b i j k l x y : ℕ} [Fact p.Prime] {z : ℕ → ℤ}
variable {S T:Finset ℕ}

open Torus.Compression.Pivot.Majority.Rays.Fan

variable {r:ZMod p}

open Torus.Compression.Pivot.Majority.Rays.Fan.Tall
variable {h e : ℕ}

namespace Last
variable {c u v w : ℕ}

variable {α β γ ξ η : ZMod p}

variable {f:ℕ→ZMod p→ZMod p}

namespace Three
variable {F:ℕ→ZMod 3→ZMod 3} {A B C I J:ZMod 3}

namespace Grid
variable {Y:ℕ→ZMod 3} {D E R S₁ T₁ W:ZMod 3}

def band (m:ℕ) (z:ℕ→ℤ) (a r:ZMod 3):Finset ℕ:=
  (range (3^(m+2))).filter fun (x:ℕ)=>color m z x=a+r*x

def lineCell (m:ℕ) (z:ℕ→ℤ) (a r i:ZMod 3):Finset ℕ:=
  (cell m (color m z) i (a+r*i)).image (put i)

def quotient (m:ℕ) (z:ℕ→ℤ) (a r:ZMod 3) (x:ℕ):ℤ:=
  (low 3 (m+1) z x-(a.val+r.val*(x:ℤ)))/3

theorem row_fixed (m:ℕ) (z:ℕ→ℤ) (a r i:ZMod 3):
    Fixed (fun x:ℕ=>(x:ℤ)) (lineCell m z a r i) i:=by
  intro u U
  obtain ⟨x,_,rfl⟩:=mem_image.mp U
  simp [put_cast]

theorem row_sub (m:ℕ) (z:ℕ→ℤ) (a r i:ZMod 3):lineCell m z a r i⊆band m z a r:=by
  intro u U
  obtain ⟨x,X,rfl⟩:=mem_image.mp U
  obtain ⟨V,Y⟩:=mem_filter.mp X
  exact mem_filter.mpr ⟨mem_range.mpr (put_lt i (mem_range.mp V)),by rw [put_cast];exact Y⟩

theorem row_size (m:ℕ) (z:ℕ→ℤ) (a r i:ZMod 3):
    (lineCell m z a r i).card=(cell m (color m z) i (a+r*i)).card:=by
  apply card_image_of_injective
  intro u v E
  simpa only [put_div] using congrArg (fun x:ℕ=>x/3) E

theorem lift_on {t c:ℤ} (X:x∈band m z A R)
    (Q:On 3 (m+1) (fun u:ℕ=>(u:ℤ)) (quotient m z A R) x t c):
    low 3 (m+1) z x ≡ (R.val+(3:ℤ)*t)*x+(A.val+3*c) [ZMOD (3:ℤ)^(m+2)]:=by
  have K:((3:ℕ):ℤ)∣low 3 (m+1) z x-(A.val+R.val*(x:ℤ)):=by
    rw [←Int.modEq_iff_dvd,←ZMod.intCast_eq_intCast_iff]
    simpa [color,tint,low] using (mem_filter.mp X).2.symm
  have B:(3:ℤ)*quotient m z A R x=low 3 (m+1) z x-(A.val+R.val*(x:ℤ)):=
    Int.mul_ediv_cancel' K
  rw [pow_succ']
  have T:(3:ℤ)*quotient m z A R x ≡ 3*(t*x+c) [ZMOD 3*(3:ℤ)^(m+1)]:=Q.mul_left'
  convert T.add_left (A.val+R.val*(x:ℤ)) using 1
  · rw [B];ring
  · ring

theorem Board.clear (H:Board m z) (a r:ZMod 3):
    Clear 3 (m+1) (fun u:ℕ=>(u:ℤ)) (quotient m z a r) (band m z a r):=by
  intro i X j U k V D E N t c P Q L
  let S:=range (3^(m+2))
  let p:S:=⟨i,(mem_filter.mp X).1⟩
  let q:S:=⟨j,(mem_filter.mp U).1⟩
  let w:S:=⟨k,(mem_filter.mp V).1⟩
  have G:Cap (3^(m+2)) (3^(m+2)) (fun v:S=>patch 3 (m+1) z v):=
    (asTogether H.flat).rectangle (h:=0) H.good (Subset.refl _)
  apply G p q w (fun e=>D (congrArg Subtype.val e)) (fun e=>E (congrArg Subtype.val e))
    (fun e=>N (congrArg Subtype.val e))
  refine ⟨(j:ℤ)-i,(k:ℤ)-i,1,r.val+3*t,by simp [p,q,patch],?_,by simp [p,w,patch],?_⟩
  · simpa only [patch,p,q,Nat.cast_pow,Nat.cast_ofNat,add_sub_add_right_eq_sub,
      sub_mul,mul_comm (r.val+3*t)] using (lift_on U Q).sub (lift_on X P)
  · simpa only [patch,p,w,Nat.cast_pow,Nat.cast_ofNat,add_sub_add_right_eq_sub,
      sub_mul,mul_comm (r.val+3*t)] using (lift_on V L).sub (lift_on X P)

end Grid

end Three

end Last

end Torus.Chain.Canopy

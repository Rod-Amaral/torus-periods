import TorusFiveArborTiltDefect
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Energy
variable [Fact p.Prime]
local notation "F" => ZMod p

def project (p:ℕ) (f:ι→Point) (u:ℤ→ℤ) (i:ι):Point:=
  (((f i).1-u (f i).2)/p,(f i).2)

theorem project_iff {x z b:ℤ} :
    (x ≡ z [ZMOD p] ∧ (x-z)/p ≡ b [ZMOD m]) ↔
      x ≡ z+p*b [ZMOD ↑(p*m:ℕ)] :=by
  have P:(p:ℤ)≠0:=Int.natCast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero
  have D:x ≡ z+p*b [ZMOD ↑(p*m:ℕ)] → x ≡ z [ZMOD p]:=by
    intro E
    apply (E.of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right _ _)).trans
    rw [Int.modEq_iff_dvd,sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have L (H:x ≡ z [ZMOD p]):(x-z)/p ≡ b [ZMOD m] ↔ x ≡ z+p*b [ZMOD ↑(p*m:ℕ)]:=by
    rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd,Nat.cast_mul]
    have K:(p:ℤ)∣x-z:=Int.modEq_iff_dvd.mp H.symm
    rw [show z+p*b-x=(p:ℤ)*(b-(x-z)/p) by rw [mul_sub,Int.mul_ediv_cancel' K];ring]
    exact (Int.mul_dvd_mul_iff_left P).symm
  exact ⟨fun h=>(L h.1).mp h.2,fun h=>⟨D h,(L (D h)).mpr h⟩⟩

theorem project_pick (u v:ℤ→ℤ):
    pick m v (project p f u) (pick p u f V)=
      pick (p*m) (fun y=>u y+p*v y) f V:=by
  ext i
  rw [pick,mem_filter,pick,mem_filter,pick,mem_filter,and_assoc]
  exact and_congr_right fun _=>project_iff

theorem project_bound (B:Bound (p*m) k f V) (t c:ℤ):
    Bound m k (project p f (fun y=>t*y+c)) (pick p (fun y=>t*y+c) f V):=by
  intro l b
  rw [project_pick]
  have E:(fun y:ℤ=>t*y+c+p*(l*y+b))=(fun y=>(t+p*l)*y+(c+p*b)):=by funext y;ring
  rw [E]
  exact B _ _

theorem project_size (hm:0<m) (B:Bound (p*m) k f V):Bound p (m*k) f V:=
  fun t c=>bound_sum hm (project_bound B t c)

theorem project_abundant (hm:0<m) (A:Abundant (p*m) k d f V) (t c:ℤ):
    Abundant m k d (project p f (fun y=>t*y+c)) (pick p (fun y=>t*y+c) f V):=by
  refine ⟨project_bound A.1 t c,?_⟩
  let g (x:F):=(pick p (fun y=>t*y+x.val) f V).card
  have L (x:F):g x≤m*k:=project_size hm A.1 _ _
  have E:(∑_x:F,m*k)≤(∑x,g x)+d:=by
    simp only [g,lock,sum_const,card_univ,ZMod.card,smul_eq_mul,←mul_assoc]
    exact A.2
  have K:=deficit g (fun _=>m*k) L E (c:F)
  have R:pick p (fun y=>t*y+(c:F).val) f V=pick p (fun y=>t*y+c) f V:=by
    ext i
    simp only [pick,mem_filter,←ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_natCast,
      ZMod.natCast_zmod_val]
  unfold g at K
  rwa [R] at K

#print axioms project_abundant

end Energy

end Torus.Projection

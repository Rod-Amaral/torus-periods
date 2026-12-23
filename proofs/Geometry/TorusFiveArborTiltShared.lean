import TorusFiveArborTiltLinear
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
variable {α:Type} {h:Finset ι→α} {u v:ℤ→ℤ}

theorem shared_line (hm:0<m) (U:Local m u) {i j:ι}
    (hi:i∈pick m u f V) (hj:j∈pick m u f V):
    ∃t c:ℤ,i∈pick m (fun y=>t*y+c) f V ∧ j∈pick m (fun y=>t*y+c) f V:=by
  obtain ⟨A,B⟩:=mem_filter.mp hi
  obtain ⟨C,D⟩:=mem_filter.mp hj
  let y:=(f j).2-(f i).2
  let l:=y.gcd m
  have E:(l:ℤ)∣m:=Int.gcd_dvd_right _ _
  have K:=U l (Int.ofNat_dvd.mp E) _ _ (Int.modEq_iff_dvd.mpr
    (show (l:ℤ)∣(f j).2-(f i).2 from Int.gcd_dvd_left _ _))
  have L:(l:ℤ)∣(f j).1-(f i).1:=Int.modEq_iff_dvd.mp
    (((B.of_dvd E).trans K).trans (D.of_dvd E).symm)
  have W:hits m ((f j).1-(f i).1) y≠0:=by
    rw [hits_eq hm,ite_eq_left L]
    exact (Int.gcd_pos_of_ne_zero_right _ (Int.natCast_ne_zero.mpr hm.ne')).ne'
  obtain ⟨t,_,e⟩:=exists_ne_zero_of_sum_ne_zero W
  let a:ℤ:=t.val
  have J:(f j).1-(f i).1 ≡ a*((f j).2-(f i).2) [ZMOD m]:=by
    by_contra g
    exact e (ite_eq_right g)
  refine ⟨a,(f i).1-a*(f i).2,mem_filter.mpr ⟨A,by simp⟩,mem_filter.mpr ⟨C,?_⟩⟩
  convert J.add_right (f i).1 using 1 <;> ring

def Columnar (m:ℕ) (f:ι→Point) (V:Finset ι) (X:ι→α):Prop:=
  ∀t c:ℤ,Set.InjOn X ↑(pick m (fun y=>t*y+c) f V)

theorem Columnar.every (hm:0<m) {X:ι→α} (H:Columnar m f V X)
    (U:Local m u):Set.InjOn X ↑(pick m u f V):=by
  intro i hi j hj
  obtain ⟨t,c,I,J⟩:=shared_line hm U hi hj
  exact H t c I J

#print axioms Columnar.every

end Rigid

end Torus.Projection

import TorusFiveArborTiltLabels
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Rigid
open Transversal Strips Paired
variable [Fact p.Prime] {W:Finset ι} {u:ℤ→ℤ} {i j l:ι}
local notation "F" => ZMod p

theorem Pattern.pair (hm:0<m) (odd:2<p) (T:Pattern m p f V) (U:Local m u)
    (hi:i∈pick m u f V) (hj:j∈pick m u f V) (ne:i≠j)
    (Y:bottom p f i=bottom p f j):first p f i≠first p f j:=by
  have I:i∈piece f (pick m u f V) (bottom p f i):=mem_filter.mpr ⟨hi,rfl⟩
  have J:j∈piece f (pick m u f V) (bottom p f i):=mem_filter.mpr ⟨hj,Y.symm⟩
  exact fun e=>ne ((T.frame hm odd U ⟨i,I⟩).1 I J e)

theorem Pattern.same (hm:0<m) (odd:2<p) (T:Pattern m p f V) (U:Local m u)
    (hi:i∈pick m u f V) (hj:j∈pick m u f V) (hl:l∈pick m u f V)
    (ij:i≠j) (il:i≠l) (jl:j≠l) (L:Line p (p^2) (f i) (f j) (f l)):
    bottom p f j=bottom p f i ∧ bottom p f l=bottom p f i:=by
  have D:(p:ℤ)∣↑(p^2:ℕ):=Int.natCast_dvd_natCast.mpr (dvd_pow_self _ (by decide))
  obtain ⟨v,w,a,b,A,B,C,G⟩:=L
  have P:Line p p (f i) (f j) (f l):=⟨v,w,a,b,A,B.of_dvd D,C,G.of_dvd D⟩
  have E:(first p f j-first p f i)*(bottom p f l-bottom p f i)=
      (bottom p f j-bottom p f i)*(first p f l-first p f i):=
    (plane_line (Tree.prime p) _ _ _).mp P
  by_cases J:bottom p f j=bottom p f i
  · have K:=sub_ne_zero.mpr (T.pair hm odd U hj hi ij.symm J)
    rw [J,sub_self,zero_mul] at E
    exact ⟨J,sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left K)⟩
  have M:bottom p f l≠bottom p f i:=by
    intro N
    have K:=sub_ne_zero.mpr (T.pair hm odd U hl hi il.symm N)
    rw [N,sub_self,mul_zero] at E
    exact mul_ne_zero (sub_ne_zero.mpr J) K E.symm
  have N:bottom p f j=bottom p f l:=by
    by_contra q
    have K:({bottom p f i,bottom p f j,bottom p f l}:Finset F)⊆
        (pick m u f V).image (bottom p f):=by
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj,mem_image_of_mem _ hl⟩
    have R:=card_le_card K
    rw [T.labels hm odd U] at R
    simp [Ne.symm J,M.symm,q] at R
  rw [←N,mul_comm (first p f j-first p f i)] at E
  have X:=mul_left_cancel₀ (sub_ne_zero.mpr J) E
  exact (T.pair hm odd U hj hl jl N (sub_left_inj.mp X)).elim

theorem Pattern.safeEvery (hm:0<m) (big:5≤p) (co:m.Coprime p)
    (T:Pattern m p f V) (U:Local m u):safe p (p^2) f (pick m u f V):=by
  intro i hi j hj l hl ij il jl L
  have odd:2<p:=by omega
  obtain ⟨J,K⟩:=T.same hm odd U hi hj hl ij il jl L
  have I:i∈piece f (pick m u f V) (bottom p f i):=mem_filter.mpr ⟨hi,rfl⟩
  obtain ⟨x,R⟩:=T.matches hm big co U ⟨i,I⟩
  obtain ⟨a,ha,ax,ay⟩:=R i I
  obtain ⟨b,hb,bx,by'⟩:=R j (mem_filter.mpr ⟨hj,J⟩)
  obtain ⟨c,hc,cx,cy⟩:=R l (mem_filter.mpr ⟨hl,K⟩)
  have H:safe p (p^2) f (pick m (fun _=>x) f V):=by
    simpa only [zero_mul,zero_add] using (T 0 x).2
  refine H _ ha _ hb _ hc ?_ ?_ ?_ (line_congr ax ay bx by' cx cy L)
  · rintro rfl
    exact T.pair hm odd U hi hj ij J.symm ((ZMod.intCast_eq_intCast_iff ..).mpr (ax.trans bx.symm))
  · rintro rfl
    exact T.pair hm odd U hi hl il K.symm ((ZMod.intCast_eq_intCast_iff ..).mpr (ax.trans cx.symm))
  rintro rfl
  exact T.pair hm odd U hj hl jl (J.trans K.symm) ((ZMod.intCast_eq_intCast_iff ..).mpr (bx.trans cx.symm))

#print axioms Pattern.safeEvery

end Rigid

end Torus.Projection

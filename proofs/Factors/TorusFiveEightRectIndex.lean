import TorusFiveEightRectFan
import TorusFiveEightRectNormal

namespace Torus.Rectangle8
open Torus.TwentyFour (ok3)
open Finset

theorem ok_square (g : H → Point) (c : Cap 8 8 g) {i j k : H} (ij : i≠j) (ik : i≠k) (jk : j≠k) :
    ok3 ((g i).1:H) ((g j).1:H) ((g k).1:H) ((g i).2:H) ((g j).2:H) ((g k).2:H) := by
  intro t
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective t
  constructor
  · intro l r
    apply c i j k ij ik jk
    exact ⟨(g j).1-(g i).1,(g k).1-(g i).1,1,u,by simp,
      by rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm];exact l,
      by simp,
      by rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm];exact r⟩
  intro l r
  apply c i j k ij ik jk
  exact ⟨(g j).2-(g i).2,(g k).2-(g i).2,u,1,
    by rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm];exact l,
    by simp,by rw [← ZMod.intCast_eq_intCast_iff,Int.cast_sub,Int.cast_mul,Int.cast_sub,mul_comm];exact r,
    by simp⟩

theorem Base.fan {B : Board} {i j : I} {m : H} (h : Base B i j m) : ∃ w, Fan m w := by
  choose g outside ray using B.all_slopes i h.full
  have p0 : B.p i=0 := by rw [Board.p,h.y0,map_zero]
  have p1 : B.p j=0 := by rw [Board.p,h.y1,map_zero]
  have par (t : H) : B.p (g t)=1 :=
    (by decide : ∀ a : P, a ≠ 0 → a=1) _ ((outside t).trans_eq p0)
  let w (t : H) : H := ↑((B.f (g t)).2/2)
  have he (t : H) : red (B.y (g t))=2*w t+1 := by
    have e := par t
    rw [B.par] at e
    have je := (ZMod.intCast_eq_intCast_iff (B.f (g t)).2 1 2).mp (by simpa using e)
    have em : (B.f (g t)).2%2=1 := je
    have eq : (B.f (g t)).2 = 2*((B.f (g t)).2/2)+1 := by omega
    rw [Board.y,map_intCast]
    exact (congrArg (fun n : ℤ => (n:H)) eq).trans (by simp [w])
  have hor (t : H) : B.x (g t) = X t (w t) := by
    have e := (mem_filter.mp (ray t)).2
    simpa only [Board.d,h.x0,h.y0,sub_zero,he,X] using e
  have inject : Function.Injective g := by
    have left (t : H) : B.x (g t)*red (B.y (g t))=t := by
      rw [hor,he,X,mul_assoc,odd,mul_one]
    exact Function.LeftInverse.injective (g:=fun v => B.x v*red (B.y v)) left
  have meet (t : H) : other m t (w t) ∈ long (B.d j (g t)) := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Board.d,h.x1,h.y1,sub_zero,hor,he,other,X,sub_mul,mul_assoc,odd,mul_one]
  refine ⟨w,?_,?_⟩
  · intro t u e
    change other m t (w t)=other m u (w u) at e
    by_contra ne
    have d (r : H) : j≠g r := fun E => (outside r) (by rw [← E,p0,p1])
    have cut := B.cleanL (d t) (d u) (inject.ne ne)
    exact disjoint_left.mp cut (meet t) (e.symm ▸ meet u)
  intro r s t rs rt st
  have c := compress (fun n => B.f (g n))
    (fun _ _ _ a b d => B.cap _ _ _ (inject.ne a) (inject.ne b) (inject.ne d))
    (fun a b => by rw [← B.par,← B.par,par,par])
  rw [← hor,← hor,← hor]
  exact ok_square _ c rs rt st

#print axioms Base.fan
end Torus.Rectangle8

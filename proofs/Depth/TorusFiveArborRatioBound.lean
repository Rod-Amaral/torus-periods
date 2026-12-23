import TorusFiveArborRatioShrink
namespace Torus.Near
open Finset ArcGap Tall Ovals
open scoped Classical
variable {m n p q a b k t u v d N r s : ℕ} {I J : Type}

theorem Paint.move (H:Paint m n (tau r s) N) (hm:0<m) (hr:0<r) (hs:0<s)
    (co:(m*n).Coprime (r*s)) : N≤tau (m*r) (n*s):=by
  obtain ⟨f,w,F⟩:=H
  obtain ⟨g,G⟩:=tau_spec hr hs
  have lift (i:Fin N):=glue co (f i) (g (w i))
  refine le_tau (Nat.mul_pos hm hr) ⟨fun i=>Classical.choose (lift i),?_⟩
  intro i j k ij ik jk L
  obtain ⟨ia,ib,ic,id⟩:=Classical.choose_spec (lift i)
  obtain ⟨ja,jb,jc,jd⟩:=Classical.choose_spec (lift j)
  obtain ⟨ka,kb,kc,kd⟩:=Classical.choose_spec (lift k)
  obtain ⟨A,B⟩:=(Torus.split co _ _ _).mp L
  obtain ⟨U,V,W⟩:=F i j k ij ik jk (line_congr ia ib ja jb ka kb A)
  exact G _ _ _ U V W (line_congr ic id jc jd kc kd B)

def UniformBound (m n t d:ℕ):=
  ∀ r s:ℕ,0<r → 0<s → (m*n).Coprime (r*s) → tau r s≤t →
    m*tau r s≤tau (m*r) (n*s)+debt t d (tau r s)

theorem Paint.bound (H:Paint m n t N) (hm:0<m) (many:m*t≤N+d) :
    UniformBound m n t d := by
  intro r s hr hs co size
  obtain ⟨B,U,E⟩:=H.shrink hm size many
  exact E.trans (Nat.add_le_add_right (U.move hm hr hs co) _)

theorem uniform_iff (hp:p.Prime) (hm:0<m) (hn:0<n) (wide:Space m p d)
    (co:Nat.Coprime (m*n) (p*p)) (large:7≤p) (few:d<2*m) (enough:d+3≤p+1) :
    m*(p+1)≤tau (m*p) (n*p)+d ↔ UniformBound m n (p+1) d:=by
  let _ : NeZero m:=⟨hm.ne'⟩
  constructor
  · intro H
    exact (color hp hn wide co large few enough H).bound hm H
  intro H
  have E:=plane p hp (by omega)
  have F:=H p p hp.pos hp.pos co E.le
  rwa [E,debt,Nat.sub_self,Nat.sub_zero] at F

theorem point_iff (hp:p.Prime) (hm:0<m) (hn:0<n) (wide:Space m p d)
    (co:Nat.Coprime (m*n) (p*p)) (large:7≤p) (few:d<2*m) (enough:d+3≤p+1) :
    m*(p+1)≤tau (m*p) (n*p)+d ↔ ∃N,Paint m n (p+1) N ∧ m*(p+1)≤N+d:=by
  let _ : NeZero m:=⟨hm.ne'⟩
  refine ⟨fun H=>⟨_,color hp hn wide co large few enough H,H⟩,?_⟩
  rintro ⟨N,U,E⟩
  exact (uniform_iff hp hm hn wide co large few enough).mpr (U.bound hm E)
end Torus.Near

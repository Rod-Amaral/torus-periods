import TorusFiveArborBellUp
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Bell
open Genuine

theorem lower (R:0<r) (M:0<m) (H:FullCount (r*m) k (larger r k f) (addColumns r m k V)):
    FullCount m k f V:=by
  obtain ⟨α,g,U,W,T⟩:=H
  have K (i:α) (I:i∈U):∃P:Point,g i=scale r P:=by
    have D (t:ℤ):(r:ℤ)∣(g i).1-t*(g i).2:=by
      by_contra Z
      have J:=T t ((g i).1-t*(g i).2)
      rw [outside R M _ _ Z] at J
      have A:0<(pick (r*m) (fun y=>t*y+((g i).1-t*(g i).2)) g U).card:=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨I,by simp⟩⟩
      omega
    have X:(r:ℤ)∣(g i).1:=by simpa using D 0
    have Y:(r:ℤ)∣(g i).2:=by simpa using dvd_sub X (D 1)
    obtain ⟨x,L⟩:=X
    obtain ⟨y,B⟩:=Y
    exact ⟨(x,y),Prod.ext L B⟩
  choose! h E using K
  refine ⟨α,h,U,by have:=larger_size R m k V;omega,?_⟩
  intro t c
  have A:=T t (r*c)
  rw [inside R M] at A
  have D:pick (r*m) (fun y=>t*y+r*c) g U=pick m (fun y=>t*y+c) h U:=by
    apply filter_congr
    intro i I
    change Pass (r*m) t (r*c) (g i) ↔ Pass m t c (h i)
    rw [E i I]
    exact scale_pass R
  rwa [D] at A

end Bell


end Rect

end Torus.Projection.Energy.Fill

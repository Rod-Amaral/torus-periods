import TorusFiveArborPerfectDigits
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}
variable {Y:ℕ→ι→Finset (Dir p)} {x y:Plane p}


theorem have_axis (p:ℕ) [Fact p.Prime] (x y:Plane p) :
    ∃a:Dir p,axisMap p a x=axisMap p a y:=by
  by_cases C:x.1=y.1
  · exact ⟨none,by simp [axisMap,C]⟩
  let s:ZMod p:=(x.2-y.2)/(x.1-y.1)
  have V:s*(x.1-y.1)=x.2-y.2:=div_mul_cancel₀ _ (sub_ne_zero.mpr C)
  refine ⟨some s,?_⟩
  rw [axisMap,axisMap,Prod.mk.injEq]
  exact ⟨by linear_combination -V,rfl⟩

theorem flip_axis (D:Finset (Dir p)) (N:x≠y):
    Shares (axisMap p) D x y ↔ ¬Shares (axisMap p) (univ \ D) x y := by
  constructor
  · rintro ⟨a,A,C⟩ ⟨b,B,H⟩
    exact N (axes p a b (fun K=>(mem_sdiff.mp B).2 (K ▸ A)) _ _ C H)
  intro Q
  obtain ⟨a,K⟩:=have_axis p x y
  have P:a∈D:=by
    by_contra A
    exact Q ⟨a,mem_sdiff.mpr ⟨mem_univ _,A⟩,K⟩
  exact ⟨a,P,K⟩

def links (p m:ℕ) (f:ι→Point) (Y:ℕ→ι→Finset (Dir p)) (u v:ι):Prop :=
  ∃j<m,same p f j u v ∧ digit p f j u≠digit p f j v ∧
    Shares (axisMap p) (Y j u) (digit p f j u) (digit p f j v)

omit [Fact p.Prime] in
theorem same.lower (H:same p f j u v) (L:k≤j) : same p f k u v :=
  ⟨(pow_dvd_pow _ L).trans H.1,(pow_dvd_pow _ L).trans H.2⟩

theorem atDigit (J:j<m) (A:same p f j u v) (N:digit p f j u≠digit p f j v) :
    links p m f Y u v ↔ Shares (axisMap p) (Y j u) (digit p f j u) (digit p f j v) := by
  refine ⟨?_,fun K=>⟨j,J,A,N,K⟩⟩
  rintro ⟨k,_,B,D,K⟩
  rcases lt_trichotomy j k with H|rfl|H
  · exact False.elim (N (A.step.mpr (B.lower H)))
  · exact K
  exact False.elim (D (B.step.mpr (A.lower H)))

end Torus.Decomposition

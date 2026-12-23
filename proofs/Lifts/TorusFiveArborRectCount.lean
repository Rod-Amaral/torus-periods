import TorusFiveArborRectMain
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

open Genuine

noncomputable def demand (m n k:ℕ) (f:ι→Point) (V:Finset ι) (u:Play m) (v:Play n):ℤ:=
  k-∑i∈V,hit u (f i)*hit v (f i)

theorem demand_mass (hm:0<m) (hn:0<n) (k:ℕ) (f:ι→Point) (V:Finset ι):
    mass (demand m n k f V)=↑(m*n*k:ℕ)-(V.card:ℤ):=by
  unfold demand
  rw [mass_sub,mass_const,count_atoms hm hn]

theorem demand_span (hm:0<m) (hn:0<n) (k:ℕ) (f:ι→Point) (V:Finset ι):
    Span m n (demand m n k f V):=
  .sub (Made.constant hm hn k).span
    (Made.sum (F:=fun i=>atom m n (f i) (f i)) (fun _ _=>.unit _ _)).span

theorem pick_hits (u:Play m) (v:Play n) (f:ι→Point) (V:Finset ι):
    ((pick n v.val f (pick m u.val f V)).card:ℤ)=∑i∈V,hit u (f i)*hit v (f i):=by
  rw [pick,pick,card_filter,sum_filter]
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  apply sum_congr rfl
  intro i _
  unfold hit
  split_ifs <;>simp

theorem demand_positive (C:m.Coprime n)
    (H:∀u:ℤ→ℤ,Local (m*n) u → (pick (m*n) u f V).card≤k):
    Positive (demand m n k f V):=by
  intro u v
  obtain ⟨w,W,L⟩:=Rigid.merge (f:=f) (V:=V) C u.property v.property
  have K:=H w W
  rw [L] at K
  rw [demand,←pick_hits,sub_nonneg]
  exact_mod_cast K

theorem completed (C:m.Coprime n) (hm:0<m) (hn:0<n) (H:Made m n (demand m n k f V)):
    FullCount (m*n) k f V:=by
  obtain ⟨α,U,l,r,B,T⟩:=H.list hm hn
  rw [demand_mass hm hn] at B
  have A (i:α):∃P,Same m P (l i) ∧ Same n P (r i):=by
    obtain ⟨P,X,Y,Z,W⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
      ((C.mul_right C).mul_left (C.mul_right C)) (l i) (r i)
    exact ⟨P,⟨X,Y⟩,Z,W⟩
  choose z L using A
  refine ⟨α,z,U,by omega,?_⟩
  intro t c
  let a:=fun y:ℤ=>t*y+c
  let u:Play m:=⟨a,fun _ _ _ _ Q=>(Q.mul_left _).add_right _⟩
  let v:Play n:=⟨a,fun _ _ _ _ Q=>(Q.mul_left _).add_right _⟩
  have E (i:α):hit u (l i)*hit v (r i)=hit u (z i)*hit v (z i):=by
    rw [same_hit (L i).1,same_hit (L i).2]
  have F {δ:Type} (g:δ→Point) (S:Finset δ):((pick (m*n) a g S).card:ℤ)=∑i∈S,hit u (g i)*hit v (g i):=by
    rw [pick_mul (u:=a) (v:=a) C (fun _=>.refl _) (fun _=>.refl _)]
    exact pick_hits u v g S
  have Q:=T u v
  simp only [demand,E,←F] at Q
  change (pick (m*n) a f V).card+(pick (m*n) a z U).card=k
  omega

end Rect

end Torus.Projection.Energy.Fill

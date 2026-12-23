import TorusFiveArborLayersAxis
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}


namespace Layers
open Genuine
variable {F G:ι→Point} {x₀ y₀:ι} {R:Root p (p*m)} {Z:Play (p*m)→Play n→ℤ} {X Y:Play (p*m)}

def Complete (m n:ℕ):Prop:=
  ∀D:Play m→Play n→ℤ,Made m n D → (∀u v,D u v≤1) → Made m n (fun u v=>1-D u v)

theorem Complete.swap (H:Complete m n):Complete n m:=by
  intro F T L
  exact (H _ T.swap (fun v u=>L u v)).swap

theorem section_made (R:Root p (p*m)) (L:l<p) (T:Made (p*m) n Z):
    Made m n (fun u v=>Z (grow R l u) v):=by
  induction T with
  | zero=>exact .zero
  | unit A B=>
    simp only [atom,grow_hit R _ _ L]
    by_cases C:digit p A.1=l
    · simp only [ite_eq_left C]
      exact .unit _ B
    simp only [ite_eq_right C,zero_mul]
    exact .zero
  | add _ _ h g=>exact h.add g

theorem same_branch (R:Root p (p*m)) (K:∀x∈V,digit p (F x).2=i)
    (X:Play (p*m)) (v:Play n):
    tally (p*m) n F G V (grow R (digit p (X.val i)) (shrink R i X)) v=
      tally (p*m) n F G V X v:=by
  apply sum_congr rfl
  intro x I
  have B:=congrArg (fun w=>hit w (F x)) (reset R X X i)
  simp only [patch_hit,ite_eq_left (K _ I)] at B
  exact congrArg (· * hit v (G x)) B

theorem extend (R:Root p (p*m)) (A:Complete m n)
    (B:Common p F V) (J:∀u v,tally (p*m) n F G V u v≤1):
    Made (p*m) n (fun u v=>1-tally (p*m) n F G V u v):=by
  obtain ⟨i,K⟩:=B
  let D:=fun l (u:Play m) (v:Play n)=>1-tally (p*m) n F G V (grow R l u) v
  have M (l:ℕ) (L:l<p):Made m n (D l):=
    A _ (section_made R L (collected _ _ F G V)) (fun _ _=>J _ _)
  have T:=Made.sum (V:=range p) (F:=fun l=>raise R (D l) i l)
    (fun l L=>(M l (mem_range.mp L)).up R i (mem_range.mp L))
  simpa only [raise,sum_ite_eq,mem_range,ite_eq_left (digit_lt R.pos _),D,same_branch R K] using T

theorem pair_step (R:Root p (p*m)) (S:Root q (q*n)) (hm:0<m) (hn:0<n)
    (A:Complete m (q*n)) (B:Complete (p*m) n):Complete (p*m) (q*n):=by
  intro D H L
  obtain ⟨α,U,F,G,_,K⟩:=H.list (Nat.mul_pos R.pos hm) (Nat.mul_pos S.pos hn)
  have E:D=tally (p*m) (q*n) F G U:=by funext u v;exact K u v
  rw [E] at L ⊢
  rcases axis R S L with X|Y
  · exact extend R A X L
  have T:tally (q*n) (p*m) G F U=fun v u=>tally (p*m) (q*n) F G U u v:=by
    funext u v
    exact sum_congr rfl (fun _ _=>mul_comm _ _)
  have W:=extend (G:=F) S B.swap Y (by rw [T];exact fun _ _=>L _ _)
  rw [T] at W
  exact W.swap

end Layers


end Rect

end Torus.Projection.Energy.Fill

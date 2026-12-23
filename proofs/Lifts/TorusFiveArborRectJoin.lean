import TorusFiveArborRectCRT
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


namespace Rect
variable {q l h i j:ℕ} {A B:Point}

variable {u v w:Play m} {g h₁:Play n} {D E:Play m→Play n→ℤ}

theorem Made.join (H:Made m n D) (co:m.Coprime n):
    Made 1 (m*n) (fun _ w=>D (partL w) (partR w)):=by
  induction H with
  | zero=>exact .zero
  | unit A B=>
    obtain ⟨P,X,Y,Z,W⟩:=glue (r:=m) (s:=m) (u:=n) (v:=n)
      ((co.mul_right co).mul_left (co.mul_right co)) A B
    have T:(fun (_:Play 1) (w:Play (m*n))=>atom m n A B (partL w) (partR w))=
        atom 1 (m*n) (0,0) P:=by
      funext u w
      rw [atom,atom,single_one,one_mul,hit_crt co,
        same_hit (show Same m P A from ⟨X,Y⟩),same_hit (show Same n P B from ⟨Z,W⟩)]
    rw [T]
    exact .unit _ _
  | add _ _ h g=>exact .add h g

theorem Solved.join {e:ℤ} (hm:0<m) (hn:0<n) (co:m.Coprime n) (K:Solved m n e):
    Solved 1 (m*n) e:=by
  intro F H P B
  obtain ⟨C,R⟩:=covers co
  have A:Made m n (split C F):=K _ (H.divide R) (fun _ _=>P _ _) ((H.weight hm hn R).le.trans B)
  rw [H.back co R]
  exact A.join co

def Thin (m d:ℕ):Prop:=
  ∀p q:ℕ,p.Prime → q.Prime → p∣m → q∣m → p≠q → d+2<p+q

theorem Thin.lower (H:Thin m d) (D:r∣m):Thin r d:=
  fun p q P Q K L=>H p q P Q (K.trans D) (L.trans D)

theorem Thin.pair (H:Thin m d):Crossing.PairLimit m d:=by
  intro p q P Q W L N _ _
  have K:=H p q P Q W L N
  unfold Crossing.loss
  omega

theorem peak (hm:0<m) (h:m≠1):
    ∃p:ℕ,p.Prime ∧ p∣m ∧ ∀q:ℕ,q.Prime → q∣m → q≤p:=by
  obtain ⟨p,P,K⟩:=Nat.exists_prime_and_dvd h
  have B:m.primeFactors.Nonempty:=⟨p,Nat.mem_primeFactors.mpr ⟨P,K,hm.ne'⟩⟩
  have W:=Nat.mem_primeFactors.mp (max'_mem m.primeFactors B)
  exact ⟨_,W.1,W.2.1,fun q Q D=>le_max' _ q (Nat.mem_primeFactors.mpr ⟨Q,D,hm.ne'⟩)⟩

end Rect

end Torus.Projection.Energy.Fill

import TorusFiveArborFillBinary
namespace Torus.Projection.Energy.Fill
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι κ:Type} {f:ι→Point} {V:Finset ι}
variable {t c x y:ℤ} {P Q:Point} {W:Finset Point}


def Allow (m d:ℕ) (B:ℕ→ℕ→Prop) :=
  (4∣m → d≤1) ∧ ∀p:ℕ,p.Prime → 2<p → p∣m → B p d

def Many (m d:ℕ) := Allow m d (fun p t=>2*t<p)
def Two (m d:ℕ) := Allow m d (fun p t=>t+2≤p)

theorem assemble_odd (hm:0<m) (Q:4∣m → d≤1)
    (H:∀n:ℕ,0<n → n∣m → ¬2∣n → Room n d ∧ Works n k d) :
    Works m k d:=by
  by_cases L:4∣m
  · have S:Small m d:=by
      intro p P _
      exact lt_of_le_of_lt (by nlinarith [Q L]:d*d≤1) P.one_lt
    exact fun _ _ _=>repair hm S _ k _ _
  by_cases R:2∣m
  · obtain ⟨n,N⟩:=R
    have D:n∣m:=N ▸ dvd_mul_left _ _
    have G:¬2∣n:=by
      intro A
      exact L (by rw [N];exact Nat.mul_dvd_mul_left 2 A)
    have J:0<n:=by omega
    obtain ⟨U,W⟩:=H n J D G
    rw [N]
    exact Works.product (by decide) J (Nat.prime_two.coprime_iff_not_dvd.mpr G) U (binary k d) W
  exact (H m hm (dvd_refl _) R).2

theorem Many.works (hm:0<m) (D:Many m d) (k:ℕ) : Works m k d:=by
  apply assemble_odd hm D.1
  intro n N W A
  have K:Half n d:=by
    intro p P G
    have Z:p≠2:=fun H=>A (H ▸ G)
    exact Or.inl (D.2 p P (lt_of_le_of_ne P.two_le Z.symm) (G.trans W))
  exact ⟨K.room,K.works N k⟩

theorem Two.works (hm:0<m) (D:Two m d) : Works m 2 d:=by
  apply assemble_odd hm D.1
  intro n N W A
  have K:Margin n d:=by
    intro p P G
    have Z:p≠2:=fun H=>A (H ▸ G)
    exact Or.inr (D.2 p P (lt_of_le_of_ne P.two_le Z.symm) (G.trans W))
  exact ⟨K.room,two N K⟩

theorem Works.four_bound (hm:0<m) (H:Works m 2 d) (D:4∣m) : d≤1:=by
  by_contra! L
  exact four ((H.restrict hm D).lower L)

end Torus.Projection.Energy.Fill

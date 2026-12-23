import TorusFiveArborOrbitRayFits
namespace Torus.Duplex
open Digits Ovals Finset Ridge Near
variable {p a b k t n d : ℕ}

theorem six_fit (hp:p.Prime) (large:273*d+414≤p) (few:Fits 6 p d)
    (many:6*(p+1)≤tau (6*p) (2^a*3^(b+1)*p)+d):
    4*(p+1-d)≤2^a+2*3^b ∧ 30*(p+1-d)≤9*2^a+13*3^b:=by
  have h:=fit_general_labels hp (by positivity:0<2^a*3^(b+1)) (six_space d large)
    (six_safe hp (by omega) _ _) (by omega) few (by omega) many
  obtain ⟨F⟩:=Fair.from_labels (by omega) h
  let G:Board 3 a b (p+1-d):=⟨F.h,F.ok⟩
  exact ⟨G.mosaic_all (by omega),G.lock_all (by omega)⟩
end Torus.Duplex

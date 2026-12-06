use hmac::{Hmac, KeyInit, Mac};
use sha2::Sha256;

fn mac(secret: &[u8], claims: &str) -> Hmac<Sha256> {
    let mut m = <Hmac<Sha256> as KeyInit>::new_from_slice(secret).expect("any key length");
    m.update(claims.as_bytes());
    m
}

pub fn mint(secret: &[u8], user: &str, exp_s: u64) -> String {
    let claims = format!("{user}.{exp_s}");
    let sig: String = mac(secret, &claims)
        .finalize()
        .into_bytes()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    format!("{claims}.{sig}")
}

pub(crate) fn verify(secret: &[u8], token: &str, now_s: u64) -> Option<String> {
    let (claims, sig) = token.rsplit_once('.')?;
    let (user, exp) = claims.rsplit_once('.')?;
    let sig = (0..sig.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(sig.get(i..i + 2)?, 16).ok())
        .collect::<Option<Vec<u8>>>()?;
    mac(secret, claims).verify_slice(&sig).ok()?;
    (exp.parse::<u64>().ok()? > now_s).then(|| user.to_string())
}

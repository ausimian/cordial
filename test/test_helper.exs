# Pre-warm shared TLS fixtures before async test suites start so concurrent
# setup_all callbacks do not overwrite :persistent_term and trigger global GCs.
_ = Cordial.Test.MockUsbmuxd.tls_materials()

ExUnit.start(assert_receive_timeout: 5_000)
